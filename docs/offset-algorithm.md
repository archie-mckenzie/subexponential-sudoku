# The offset algorithm for unrestricted Sudoku

Let $b$ be the block side. The grid has $b^2$ rows, $b^2$ columns and $N=b^4$ cells. Put $L=\ln(4N+16)$ and $D=\ln L$. The [Lean theorem `solver_with_cutoff`](../verification/Sudoku/Offset/OffsetSolver.lean) gives one fixed deterministic multitape bit machine for all sizes. If $W(b)$ is its maximum number of transitions over all boards of block side $b$, then

$$
\ln(1+W(b))=O\!\left(N\sqrt{D/L}\,\ln(2+D)\right)
\quad\text{and}\quad
\ln(1+W(b))=o\!\left(4ND/\sqrt L\right).
$$

The second scale comes from applying the [Koana–Kumabe–Nederlof Set Cover bound](https://arxiv.org/html/2612.05927v2#S1) to Sudoku. A placement covers four requirements, one each for its cell, row–digit, column–digit and box–digit. Covering all $4N$ requirements with at most $N$ placements forces an exact cover. The ratio of the two displayed scales is $\ln(2+D)/(4\sqrt D)$, which tends to zero. This compares asymptotic upper bounds. It gives no matching lower bound.

Different requests can share a row of the packet-to-tag matrix. A first marker fixes the output word. A second marker assigns every remaining wrong tag a positive square in the exponent. Extracting the required coefficient removes all such tags at once. The savings come from how this sharing affects the degree of a recursive interpolation.

## From the board to feasibility tests

The input `boardWire` contains the block side and every clue field, including blanks. The theorem covers contradictory clues and assumes a valid encoding. The controller tests the mask of clue-compatible placements. If infeasible it halts with a single false bit. Otherwise it tries deleting each of the $b^6$ possible placements, retaining each deletion that preserves feasibility. At the end, every remaining placement is indispensable, so any surviving exact cover equals the entire mask. The [output proof](../verification/Sudoku/Offset/OffsetOutput.lean) identifies the bits after the true flag as the graph of a solution, with bit $(c,d)$ set precisely when cell $c$ contains digit $d$.

For each test, a [sparse reduction](../verification/Sudoku/Offset/OffsetPre.lean) generates submasks and takes the disjunction of their answers. If the size is too small for the reduction, it can pass the original mask through. On large boards, fingerprints of size $\Theta(N/L)$ give $\exp(O(ND/L))$ work and $O(NL^3)$ placements per submask. Overlap between submasks is harmless because only feasibility matters.

### The exact switch

The [guard](../verification/Sudoku/Offset/OffsetSwitch.lean) recovers $b$ from the length $b^6$ of each incoming mask. It computes

$$
a=\lfloor\log_2 b\rfloor,\qquad
k=\left\lfloor\frac{\lfloor\log_2\lfloor a/16\rfloor\rfloor}{2}\right\rfloor
$$

using integer logarithm zero at zero. It takes the offset branch when $a\ge16$ and $k\ge67$. The [cutoff proof](../verification/Sudoku/Offset/OffsetCutoff.lean) shows that this is equivalent to $b\ge 2^{2^{138}}$ and suffices for the sparse reduction. The guard never constructs that integer.

Below the cutoff, [exhaustive search](../verification/Sudoku/Offset/OffsetExhaust.lean) tries up to $(b^6+1)^N$ words of $N$ placement indices with one extra padding symbol. It checks whether the set of selected placements lies in the mask and covers every requirement exactly once. Every solution has such a word, including the empty solution at $b=0$. This branch uses no stored answers. The machine pays for the guard and the selected branch. The finite range of exhaustive search leaves the asymptotic bound unchanged, but includes every practical board size.

## Packing the column requests

In a sparse mask let $d=(\lfloor\log_2(4N+16)\rfloor+1)^8$. [Enumerate short lists of placement indices](../verification/Sudoku/Offset/OffsetPrePick.lean). For every solution, some list contains precisely its chosen placements for all requirements of degree above $d$. Keep the guesses and every placement touching only requirements of degree at most $d$, then discard placements still incident to overloaded requirements. The [degree reduction](../verification/Sudoku/Offset/OffsetPreHeavy.lean) preserves that solution for the correct list. The sum of degrees is four times the mask size, so the guesses cost $O(N/L)$ bits.

For each band of $b$ rows, [enumerate its fillings](../verification/Sudoku/Offset/OffsetCatalog.lean) that obey the mask and the row and box constraints. The remaining test is whether the column–digit requests form a permutation of the $N$ targets. Assign bands cyclically to sites labeled by $u=2^{2k}$ bits. Each site $x$ can request at most $2dN/2^u$ distinct targets, and each target has at most $d$ possible requesting sites.

Use a thin layer of monomials

$$
V=\{\alpha\in\mathbb N^h:S-J\le|\alpha|\le S\},\quad
h=\lfloor u/(4k)\rfloor+1,\quad J=\lfloor 2^k/(4k^2)\rfloor,\quad
q=67k,\quad S=h\lfloor J/q\rfloor.
$$

Encode a word and monomial $(y,\alpha)$ by $g<K=2^u|V|$. Pad to $M=K^2 B$ targets $(g,j,\ell)$, where $j<K$, $\ell<B$ and $B=1+\lfloor8N/K^2\rfloor$. Thus $8N\le M\le9N$. A [greedy layout](../verification/Sudoku/Offset/OffsetLayout.lean) limits each site's requests in each bin $(g,j)$ to $d^2(\lfloor B/2^u\rfloor+1)$. At most one eighth of bins are full. Each of at most $d$ requesting sites rules out at most a $1/(4d)$ fraction of bins by this limit, so a bin is always available. Forced dummy rows fill the gaps and balance the sites. The final limit per site and bin is $H_*=(d^2+2)(\lfloor B/2^u\rfloor+1)$.

Represent a request by a packet $(W,o,a)$ with $W=x\oplus y$, $o=j+K-g$ and $a<H_*$ the target's rank for $(x,g,j)$. Within one packet, $j$ determines at most one $\ell$. Indeed, $j$ recovers $g$, hence $y$, then $x$ and finally the ranked target. There are $P=2^u(2K)H_*$ possible packets and $F=KB$ tags $(j,\ell)$, so $P/F\le 2^{64k}$.

## Why sharing preserves the answer

For each tuple of band fillings, square a determinant with one row per request and one column per padded target. Sum over tuples. A request from $x$ for $(g,j,\ell)$ with $g=(y,\alpha)$ uses monomial $\alpha$ and the packet for that request. On bit $i$, take row $x_i$ of

$$
I+W_i\begin{pmatrix}1&-1\\1&-1\end{pmatrix}.
$$

The [possible output words](../verification/Sudoku/Offset/SimplexOffset.lean) satisfy $y'\le y$ bitwise, with coefficient $\pm1$ at $y$. The monomial index stays fixed. Give each request weight $Y^{|y|}$ once in the product, where $|y|$ counts set bits. Extract the exponent $\sum_{\text{targets}}|y|$. Each determinant permutation uses every output word with its prescribed multiplicity. Equality of the sums forces $y'=y$ everywhere, so $g$ is correct.

Allow any tag $(j',\ell')$ in the packet. In each determinant weight the row by $Z^{g^2+2go}$ and the tag by $Z^{(j'+K-o)^2}$. The [offset identity](../verification/Sudoku/Offset/SimplexOffsetPayload.lean) gives

$$
g^2+2go+(j'+K-o)^2=2g(j'+K)+(g+o-j'-K)^2.
$$

The first term sums to a constant over the columns. Extracting exponent $4\sum_{\text{targets}}g(j+K)$ across both determinants forces every square to vanish. Thus $j'=j$ and the packet fixes $\ell'=\ell$. Exactly the valid tuples survive, each with weight one because squaring cancels signs.

## Recursion and cost

After $s$ splits, a call has $v=u-s$ bits and $m=M/2^s$ original rows. Introduce a variable $z$ with the original sum at zero and a node $t_i=i+1$ for each remaining bit. Scale each bit coefficient by $1-z/t_i$. Group at most $4k$ bits per monomial variable. Conjugating a translation on the monomial layer by polynomial shears makes the two halves at $t_i$ decouple up to controlled errors. The translation coordinate for the group containing $i$ agrees with $W_i$ through order $k-1$ there.

Two estimates control the cost of this split.

* In a suitable basis, each increase in degree of the bit operator requires a corresponding increase in Hamming weight. [Concentration of weights](../verification/Sudoku/Offset/SparseWalshPacketGap.lean) among distinct indices bounds the degree of an $n$-row minor of the bit operator by $n\sqrt{2v\ln((mP/F)/n)}$. The monomial layer adds at most $12k^2J$ per entry. The resulting [product degree](../verification/Sudoku/Offset/SimplexSizeDegree.lean) is below $vH$, where $H=64(\lfloor\sqrt k\rfloor+1)m/2^k$. Hermite interpolation therefore needs only the first $H$ Taylor coefficients at each node.
* Errors at the two boundaries of the layer start at order one. The top fraction is at most $2q/J$ and shares directions across packets. The bottom fraction is at most $2^{1-q}$, small enough even after multiplying by $P/F$. The remaining errors start at order $k$. The [determinant expansion](../verification/Sudoku/Offset/SimplexBorder.lean) keeps only subsets with fewer than $H$ units of total order. Splitting the auxiliary rows and columns leaves two independent site sums in each surviving term.

Each site belongs to exactly one child. Thus a term multiplies the returned values, while the running time adds the child costs. Writing $\mathcal E_i$ for the surviving expansions at node $i$ and $C$ for a call, the recursion charges

$$
T(C)=T_{\rm local}(C)+
\sum_{i=0}^{v-1}\sum_{e\in\mathcal E_i}\left(T(C_{i,e,0})+T(C_{i,e,1})\right).
$$

The order-one errors use at most $Hk^{64}$ directions and the order-$k$ errors use $O(m)$. Each determinant can therefore select fewer than $H$ boundary directions and fewer than $H/k$ other directions. The logarithm of the subset count is $O(H\ln(2+k)+(H/k)\ln(2+mk/H))=O(H\ln(2+k))$. Each inherited auxiliary index costs $O(\ln(2+k))$ bits over an entire path, since it suffices to record when it leaves that path. Over $6k$ levels the orders sum to $O(M\sqrt k/2^k)$, node choices cost $O(k^2)$ bits and leaf enumeration costs $O(NL/2^{6k})$ in the logarithm. Since $2^k=\Theta(\sqrt L)$ and $k=\Theta(D)$, [combining these costs](../verification/Sudoku/Offset/SimplexRateSharp.lean) gives the stated bound.

## Counting actual transitions

The [modular tests](../verification/Sudoku/Offset/OffsetModuli.lean) use $1+2u!(j+1)$ for $0\le j\le b^6$. Node differences are units. By finite differences, every positive common multiple is at least $(2u!)^{b^6+1}>2^{b^6}$. There are only $2^{b^6}$ placement masks, so zero residues everywhere certify infeasibility. Pairwise coprimality is unnecessary.

Fixed programs [flatten the coefficient arrays](../verification/Sudoku/Offset/OffsetTower.lean) of the nested Taylor rings and [traverse the recursion depth first](../verification/Sudoku/Offset/OffsetTreeJob.lean). The [compiler](../verification/Sudoku/Offset/OffsetCompile.lean) and machine simulation charge bit operations, including parsing, preprocessing, every recovery query and writing the output. Polynomial overhead preserves the logarithmic bound. The existence proof uses classical choice. It supplies neither an extracted executable nor a polynomial-space guarantee.
