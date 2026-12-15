"""Exact tests of the two offset markers at the undeformed origin.

Small signed determinants are expanded over the integers, independently
of the recursive algorithm and the modular arithmetic used at large sizes.
"""

from collections import Counter
from itertools import permutations, product
import unittest


def determinant(rows, signed=True):
    """Sparse integer polynomial in Z, indexed by degree."""
    states = {(0, 0): 1}
    for row in rows:
        nxt = Counter()
        for (mask, degree), value in states.items():
            if not value:
                continue
            for col, exponent, entry in row:
                if mask & (1 << col):
                    continue
                inversions = (mask >> (col + 1)).bit_count()
                sign = -1 if signed and inversions % 2 else 1
                nxt[mask | (1 << col), degree + exponent] += sign * entry * value
        states = nxt
    return {e: c for (_, e), c in states.items() if c}


class Routing:
    """One monomial index, all binary words, and B positions per bin."""

    def __init__(self, k, capacity, allowed=None, codes=None):
        if k <= 0 or k & (k - 1):
            raise ValueError("expected a power of two")
        self.k = k
        self.codes = codes or tuple(range(k))
        if sorted(self.codes) != list(range(k)):
            raise ValueError("expected a permutation of the word codes")
        self.slots = tuple(product(range(k), range(k), range(capacity)))
        self.index = {slot: i for i, slot in enumerate(self.slots)}
        self.primary = sum(y.bit_count() for y, j, pos in self.slots)
        # Two copies of the target phase 2g(j+K), one per determinant.
        self.secondary = 4 * sum(self.codes[y] * (j + k) for y, j, pos in self.slots)
        self.request = {}
        self.tags = {}
        if allowed is None:
            allowed = product(range(k), self.slots)
        for x, slot in allowed:
            y, j, pos = slot
            g = self.codes[y]
            serial = (pos + x + j) % capacity
            packet = (x ^ y, j + k - g, serial)
            self.request[x, slot] = packet
            tags = self.tags.setdefault(packet, {})
            if tags.setdefault(j, pos) != pos:
                raise ValueError("packet tag has two positions")

    def row(self, x, slot):
        """Expand the word matrix times every live tag of this packet."""
        w, offset, serial = self.request[x, slot]
        g = self.codes[slot[0]]
        external = g * g + 2 * g * offset
        for output in range(self.k):
            weight = 1
            for bit in range(self.k.bit_length() - 1):
                a, b, change = (v >> bit & 1 for v in (x, output, w))
                # The bit factor is I + change * [[1, -1], [1, -1]].
                weight *= int(a == b) + change * (1 - 2 * b)
            if weight:
                for j, pos in self.tags[w, offset, serial].items():
                    shift = (j + self.k - offset)**2
                    yield self.index[output, j, pos], external + shift, weight

    def marked(self, requests, signed=True):
        """Return the Y exponent and the full determinant before squaring."""
        if len(requests) != len(self.slots):
            raise ValueError("expected a square matrix")
        # The Y factor occurs once per request in the product.
        primary = sum(slot[0].bit_count() for x, slot in requests)
        rows = [tuple(self.row(x, slot)) for x, slot in requests]
        return primary, determinant(rows, signed)

    def polynomial(self, requests):
        """One signed square, keeping all terms including false responses."""
        primary, det = self.marked(requests)
        terms = Counter()
        for i, a in det.items():
            for j, b in det.items():
                terms[primary, i + j] += a * b
        return terms

    def extract(self, polynomials):
        total = Counter()
        for polynomial in polynomials:
            total.update(polynomial)
        return total[self.primary, self.secondary]


DIGITS = (1, 2, 3, 4)
ROWS = tuple(permutations(DIGITS))


def bands(board, start):
    """Raw row and box constraints only. Columns are left to the determinant."""
    rows = [[p for p in ROWS if all(not clue or clue == d
                                    for clue, d in zip(board[i], p))]
            for i in (start, start + 1)]
    return [(a, b) for a, b in product(*rows)
            if all(len(set(a[j:j+2] + b[j:j+2])) == 4 for j in (0, 2))]


def proposals(board):
    return [top + bottom for top, bottom in product(bands(board, 0), bands(board, 2))]


def houses4(grid):
    houses = list(grid) + list(zip(*grid))
    houses.extend(tuple(grid[r][c] for r in range(i, i+2) for c in range(j, j+2))
                  for i in (0, 2) for j in (0, 2))
    return houses


def valid(grid):
    return all(tuple(sorted(h)) == DIGITS for h in houses4(grid))


def oracle(board):
    """Independent search over compatible rows and explicit house checks."""
    rows = [[p for p in ROWS if all(not clue or clue == d
                                    for clue, d in zip(row, p))]
            for row in board]
    return {grid for grid in product(*rows) if valid(grid)}


def requests4(grid):
    """Band owner i//2 requests the slot encoding the column and digit."""
    return tuple((i // 2, (j // 2, j % 2, d - 1))
                 for i, row in enumerate(grid) for j, d in enumerate(row))


def parse(*rows):
    return tuple(tuple(map(int, row)) for row in rows)


def recover4(board):
    """Use only the projected coefficient for every deletion decision."""
    routing = Routing(2, 4)
    catalogue = []
    for grid in proposals(board):
        placements = {(i, j, d) for i, row in enumerate(grid) for j, d in enumerate(row)}
        catalogue.append((placements, routing.polynomial(requests4(grid))))

    def query(mask):
        return routing.extract(poly for placements, poly in catalogue if placements <= mask)

    mask = set(product(range(4), range(4), DIGITS))
    count = query(mask)
    if not count:
        return 0, None
    for placement in sorted(mask):
        trial = mask - {placement}
        if query(trial):
            mask = trial
    if len(mask) != 16:
        raise AssertionError("deletion did not leave exactly one placement per cell")
    digits = {(i, j): d for i, j, d in mask}
    grid = tuple(tuple(digits[i, j] for j in range(4)) for i in range(4))
    return count, grid


def requests2(routing, choices):
    return [(i // 2, routing.slots[t]) for i, t in enumerate(choices)]


class OffsetTests(unittest.TestCase):
    def test_all_four_row_tuples(self):
        routing = Routing(2, 1)
        polynomials = []
        for ids in product(range(4), repeat=4):
            polynomial = routing.polynomial(requests2(routing, ids))
            self.assertEqual(routing.extract([polynomial]), int(len(set(ids)) == 4), ids)
            polynomials.append(polynomial)
        self.assertEqual(routing.extract(polynomials), 24)

    def test_tied_permutations_and_cancellation(self):
        routing = Routing(2, 1)
        # Two distinct valid tuples have opposite determinant signs.
        good = [requests2(routing, ids) for ids in ((0, 1, 2, 3), (1, 0, 2, 3))]
        self.assertEqual([routing.marked(t) for t in good], [(2, {10: 1}), (2, {10: -1})])
        self.assertEqual(routing.extract(routing.polynomial(t) for t in good), 2)

        # Two terms at exactly the same exponents cancel within one determinant.
        repeated = requests2(routing, (0, 0, 2, 3))
        self.assertEqual(routing.marked(repeated, signed=False), (2, {11: 2}))
        self.assertEqual(routing.marked(repeated), (2, {}))

    def test_false_tag_survives_the_word_marker(self):
        # Removing one possible request breaks a cancellation. The false
        # response in the offset-2 packet now contributes a nonzero determinant.
        allowed = [(x, slot) for x, slot in product(range(2), Routing(2, 1).slots)
                   if (x, slot) != (0, (1, 1, 0))]
        routing = Routing(2, 1, allowed)
        repeated = requests2(routing, (0, 2, 0, 3))
        self.assertEqual(routing.marked(repeated), (routing.primary, {11: -1}))
        terms = routing.polynomial(repeated)
        self.assertEqual(terms[routing.primary, routing.secondary + 2], 1)
        self.assertEqual(routing.extract([terms]), 0)

    def test_false_word_survives_the_offset_marker(self):
        # The code is injective but reverses the order of the words.
        routing = Routing(4, 1, codes=(3, 2, 1, 0))
        repeated = [(slot[0], slot) for slot in routing.slots]
        repeated[0] = (0, (1, 3, 0))
        terms = routing.polynomial(repeated)
        self.assertEqual(terms[routing.primary + 1, routing.secondary], -10872)
        self.assertEqual(routing.extract([terms]), 0)

    def test_valid_tuple_with_many_false_responses(self):
        routing = Routing(4, 1)
        good = [(slot[0], slot) for slot in routing.slots]
        primary, det = routing.marked(good)
        self.assertEqual(primary, routing.primary)
        self.assertEqual((min(det), det[min(det)]), (264, 1))
        self.assertEqual(det[270], -2)
        self.assertEqual(routing.marked(good, signed=False)[1][270], 10)
        self.assertEqual(routing.extract([routing.polynomial(good)]), 1)

    def test_balanced_raw_boards_and_deletion(self):
        examples = [
            (parse("2030", "0302", "4020", "0204"), 1),
            (parse("2010", "0102", "1020", "0201"), 2),
            (parse("4010", "0204", "1030", "0301"), 0),
        ]
        for board, expected in examples:
            with self.subTest(board=board):
                for house in houses4(board):
                    clues = [d for d in house if d]
                    self.assertEqual((len(clues), len(set(clues))), (2, 2))
                # The unsatisfiable puzzle reaches the join with two
                # nonempty band catalogues, just like the satisfiable ones.
                self.assertGreater(len(proposals(board)), expected)
                solutions = oracle(board)
                self.assertEqual(len(solutions), expected)
                count, grid = recover4(board)
                self.assertEqual(count, expected)
                if solutions:
                    self.assertIn(grid, solutions)
                else:
                    self.assertIsNone(grid)


if __name__ == "__main__":
    unittest.main()
