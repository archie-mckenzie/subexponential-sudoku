"""Small checks of the exhaustive branch, switch, filters and residue sweep.

The switch takes the integer logarithm of the block side as input here.
This lets us cover the exact boundary without constructing the side itself.
"""

from collections import Counter
from itertools import product
from math import factorial, gcd, lcm
import unittest


def edge(position):
    row, col, digit = position
    return (("cell", row, col), ("row", row, digit), ("column", col, digit),
            ("box", (row // 2, col // 2), digit))


def load(mask):
    return Counter(r for placement in mask for r in edge(placement))


def first_pass(mask, choices, limit):
    degrees = load(mask)
    return {p for p in mask if p in choices or all(degrees[r] <= limit for r in edge(p))}


def thin(mask, choices, limit):
    return first_pass(first_pass(mask, choices, limit), set(), limit)


def use_offset(side_log):
    second_log = max(0, (side_log // 16).bit_length() - 1)
    return side_log >= 16 and second_log // 2 >= 67


def trial(b, allowed, number):
    """Decode b⁴ candidate ranks with a spare digit, then test a full cover."""
    selected = set()
    for _ in range(b**4):
        number, position = divmod(number, b**6 + 1)
        if position < b**6:
            cell, digit = divmod(position, b**2)
            row, col = divmod(cell, b**2)
            selected.add((row, col, digit))
    if not selected <= allowed:
        return False
    requirements = Counter()
    for row, col, digit in selected:
        box = (row // b, col // b)
        requirements.update([("cell", row, col), ("row", row, digit),
                             ("column", col, digit), ("box", box, digit)])
    return len(requirements) == 4*b**4 and all(c == 1 for c in requirements.values())


class MachineVariantTests(unittest.TestCase):
    def test_exact_switch(self):
        exponent = 1 << 138
        for side_log in (0, 1, 15, 16, exponent//2, exponent-1, exponent, exponent+1):
            self.assertEqual(use_offset(side_log), side_log >= exponent)

    def test_entire_search_at_zero_and_one(self):
        self.assertTrue(trial(0, set(), 0))
        for allowed in (set(), {(0, 0, 0)}):
            self.assertEqual([trial(1, allowed, i) for i in range(2)],
                             [bool(allowed), False])

    def test_ranked_trials_on_four_by_four(self):
        # Check particular ranks without performing the full 65**16 sweep.
        grid = [(r, c, (2*r + r//2 + c) % 4) for r, c in product(range(4), repeat=2)]

        def encode(entries):
            return sum((16*r + 4*c + d) * 65**i for i, (r, c, d) in enumerate(entries))

        full = set(product(range(4), repeat=3))
        self.assertTrue(trial(2, set(grid), encode(grid)))
        self.assertTrue(trial(2, full, encode(grid[::-1])))
        self.assertFalse(trial(2, set(grid[1:]), encode(grid)))
        self.assertFalse(trial(2, full, encode(grid[:-1] + [grid[0]])))
        self.assertFalse(trial(2, full, encode(grid[:-1]) + 64 * 65**15))
        # This Latin square violates the box constraints.
        latin = [(r, c, (r+c) % 4) for r, c in product(range(4), repeat=2)]
        self.assertFalse(trial(2, full, encode(latin)))

    def test_simultaneous_witnesses(self):
        # A valid grid plus two false placements at one cell. All four
        # requirements of a placement may be overloaded together.
        cells = tuple(product(range(4), repeat=2))
        solution = {(r, c, (r*2 + r//2 + c) % 4) for r, c in cells}
        self.assertEqual(set(load(solution).values()), {1})
        mask = solution | {(0, 0, 1), (0, 0, 2)}
        for k in (1, 2, 3):
            degrees = load(mask)
            witnesses = {p for p in solution if any(degrees[r] > k for r in edge(p))}
            self.assertEqual(thin(mask, witnesses, k) & solution, solution)
            for choices in (set(), mask, witnesses, mask - solution):
                reduced = thin(mask, choices, k)
                self.assertLessEqual(reduced, mask)
                self.assertLessEqual(max(load(reduced).values(), default=0), k)
        self.assertGreater(max(load(first_pass(mask, mask, 1)).values()), 1)
        self.assertFalse(solution <= thin(mask, mask, 1))

    def test_residues_without_coprimality(self):
        for u in range(8):
            d = 2 * factorial(u)
            for t in (0, 1, 4, 8, 64):
                moduli = [1 + d * (j + 1) for j in range(t + 1)]
                self.assertTrue(all(gcd(m, factorial(u)) == 1 for m in moduli))
                self.assertGreaterEqual(lcm(*moduli), d ** (t + 1))
                for count in (0, 1, 2**t - 1, 2**t):
                    self.assertEqual(any(count % m for m in moduli), count != 0)
        # The count can vanish in two correlated trials, yet survive a third.
        self.assertEqual([9 % m for m in (3, 9, 5)], [0, 0, 4])
