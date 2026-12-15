import Sudoku.CanonicalClauseEnumeration

/-! Numerically ordered fixed-width keys for the canonical upstream CNF wire.
Each literal code is increased by one. Zero digits terminate a clause. -/
namespace Sudoku.Frontier.DigitWireClausesOrder
open OAI.Algorithms.SubexponentialSAT

/-- A big-endian padded rank in radix `B`. -/
def key (B : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | w+1, x::xs => (x+1)*B^w + key B w xs

/-- Read successive high digits; zero is the end-of-clause marker. -/
def decode (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | w+1, q => match q / B^w with
    | 0 => []
    | x+1 => x :: decode B w (q % B^w)

theorem key_lt {B : ℕ} (hp : 0 < B) (w : ℕ) (xs : List ℕ)
    (hb : ∀ x ∈ xs, x + 1 < B) : key B w xs < B ^ w := by
  induction w generalizing xs with
  | zero => simp [key]
  | succ w ih =>
    cases xs with
    | nil => simpa [key] using pow_pos hp (w+1)
    | cons x xs =>
      have ht := ih xs (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      have hx := hb x List.mem_cons_self
      have he := Nat.mul_le_mul_left (B^w) hx
      simp only [pow_succ, key]
      calc
        _ < (x+1)*B^w + B^w := Nat.add_lt_add_left ht _
        _ = (x+1+1)*B^w := by ring
        _ ≤ _ := by simpa [Nat.mul_comm] using he

theorem decode_key {B : ℕ} (hp : 0 < B) (w : ℕ) (xs : List ℕ)
    (hl : xs.length ≤ w) (hb : ∀ x ∈ xs, x + 1 < B) :
    decode B w (key B w xs) = xs := by
  induction w generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, decode]
  | succ w ih =>
    cases xs with
    | nil => simp [key, decode]
    | cons x xs =>
      have ht : ∀ y ∈ xs, y + 1 < B := fun y hy => hb y (List.mem_cons_of_mem _ hy)
      have hr := key_lt hp w xs ht
      have hl' : xs.length ≤ w := by simpa using hl
      have hpow := pow_pos hp w
      have hd : ((x+1)*B^w + key B w xs)/(B^w) = x+1 := by
        rw [Nat.mul_comm (x+1), Nat.mul_add_div hpow, Nat.div_eq_of_lt hr, Nat.add_zero]
      simp [key, decode, hd,
        Nat.mod_eq_of_lt hr, Nat.add_mod, ih xs hl' ht]

theorem key_strict {B : ℕ} (hp : 0 < B) (w : ℕ) {xs ys : List ℕ}
    (hx : xs.length ≤ w) (hy : ys.length ≤ w)
    (hbx : ∀ x ∈ xs, x+1 < B) (hby : ∀ y ∈ ys, y+1 < B)
    (hlt : xs < ys) : key B w xs < key B w ys := by
  induction w generalizing xs ys with
  | zero =>
    have h1 : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have h2 : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h1,h2] at hlt
  | succ w ih =>
    change List.Lex (· < ·) xs ys at hlt
    cases hlt with
    | nil =>
      simp only [key]
      positivity
    | rel hab =>
      rename_i a as b bs
      have hrem := key_lt hp w as (fun t ht => hbx t (List.mem_cons_of_mem _ ht))
      change (a+1)*B^w + key B w as < (b+1)*B^w + key B w bs
      calc
        _ < (a+1)*B^w + B^w := Nat.add_lt_add_left hrem _
        _ = (a+1+1)*B^w := by ring
        _ ≤ (b+1)*B^w := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
    | cons h =>
      apply Nat.add_lt_add_left
      apply ih (by simpa using hx) (by simpa using hy)
        (fun t ht => hbx t (List.mem_cons_of_mem _ ht))
        (fun t ht => hby t (List.mem_cons_of_mem _ ht)) h

private theorem clause_bound {n : ℕ} (C : SAT.Clause (Fin n)) :
    ∀ x ∈ Encoding.clauseNumbers C, x+1 < 2*n+1 := by
  intro x hx
  have := Encoding.mem_clauseNumbers_lt hx
  omega

/-- Filtering the bounded ascending integer scan produces exactly the order
expected by the native SAT source. The predicate may be implemented independently. -/
theorem enum_eq_cnfNumbers {n : ℕ} (w : ℕ) (F : SAT.CNF (Fin n)) (hw : SAT.WidthAtMost w F)
    (keep : ℕ → Bool)
    (hk : ∀ q < (2*n+1)^w, keep q = true ↔
      ∃ C ∈ F, key (2*n+1) w (Encoding.clauseNumbers C) = q) :
    (((List.range ((2*n+1)^w)).filter keep).map (decode (2*n+1) w)) =
      Encoding.cnfNumbers F := by
  let B := 2*n+1
  have hp : 0 < B := by dsimp [B]; omega
  have mem (xs : List ℕ) : xs ∈ Encoding.cnfNumbers F ↔
      ∃ C ∈ F, Encoding.clauseNumbers C = xs := by simp [Encoding.cnfNumbers]
  have hl {xs : List ℕ} (h : xs ∈ Encoding.cnfNumbers F) : xs.length ≤ w := by
    obtain ⟨c,hc,rfl⟩ := (mem _).mp h
    simpa using hw c hc
  have hb {xs : List ℕ} (h : xs ∈ Encoding.cnfNumbers F) : ∀ x ∈ xs, x+1 < B := by
    obtain ⟨c,_,rfl⟩ := (mem _).mp h
    exact clause_bound c
  have he : (List.range (B^w)).filter keep = (Encoding.cnfNumbers F).map (key B w) := by
    apply (List.pairwise_lt_range.filter _).eq_of_mem_iff
    · rw [List.pairwise_map]
      have hs := (F.image Encoding.clauseNumbers).sortedLT_sort.pairwise
      change (Encoding.cnfNumbers F).Pairwise (· < ·) at hs
      exact hs.imp_of_mem fun ha hb' hab =>
        key_strict hp w (hl ha) (hl hb') (hb ha) (hb hb') hab
    · intro q
      simp only [List.mem_filter, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨hlt,hq⟩
        obtain ⟨C,hC,heq⟩ := (hk q hlt).mp hq
        exact ⟨_, (mem _).mpr ⟨C,hC,rfl⟩, heq⟩
      · rintro ⟨xs,hxs,rfl⟩
        have hlt := key_lt hp w xs (hb hxs)
        obtain ⟨C,hC,rfl⟩ := (mem _).mp hxs
        exact ⟨hlt,(hk _ hlt).mpr ⟨C,hC,rfl⟩⟩
  change ((List.range (B^w)).filter keep).map (decode B w) = _
  rw [he,List.map_map]
  calc
    _ = (Encoding.cnfNumbers F).map id := List.map_congr_left fun xs hxs =>
      decode_key hp w xs (hl hxs) (hb hxs)
    _ = _ := List.map_id _

/-- A membership callback can compare sets, provided the digit guard removes
non-increasing words and nonzero suffixes following the end marker. -/
theorem enum_eq_cnfNumbers_of_guard {n : ℕ} (w : ℕ) (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost w F) (keep : ℕ → Bool)
    (hk : ∀ q < (2*n+1)^w, keep q = true ↔
      let xs := decode (2*n+1) w q
      xs.Pairwise (· < ·) ∧ key (2*n+1) w xs = q ∧
      ∃ C ∈ F, xs.toFinset = C.image Encoding.literalCode) :
    (((List.range ((2*n+1)^w)).filter keep).map (decode (2*n+1) w)) =
      Encoding.cnfNumbers F := by
  apply enum_eq_cnfNumbers w F hw keep
  intro q hq
  rw [hk q hq]
  dsimp only
  constructor
  · rintro ⟨hs,hkey,C,hC,hset⟩
    have he : Encoding.clauseNumbers C = decode (2*n+1) w q := by
      unfold Encoding.clauseNumbers
      rw [← hset]
      exact (List.toFinset_sort _ hs.nodup).mpr (hs.imp fun hab => le_of_lt hab)
    exact ⟨C,hC,he ▸ hkey⟩
  · rintro ⟨C,hC,rfl⟩
    rw [decode_key (by omega) w _ (by simpa using hw C hC) (clause_bound C)]
    exact ⟨(C.image Encoding.literalCode).sortedLT_sort.pairwise,rfl,C,hC,by simp [Encoding.clauseNumbers]⟩

end Sudoku.Frontier.DigitWireClausesOrder
