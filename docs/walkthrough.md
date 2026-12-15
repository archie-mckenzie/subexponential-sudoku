# How the offset solver works

1. **Split the grid.** Cut the board into three strips. We call them bands. Each box lies inside one band.
2. **Fill each band.** Keep the clues. Put each digit once in every row and box. For now, ignore the columns.
3. **Check the columns.** Column four has two 7s. Column five has two 6s. These bands don’t fit together.
4. **Find a match.** Swap the 6 and 7 in the top row. Now each column has all nine digits. The puzzle is complete.

## What happens as the board grows?

A standard Sudoku box has three rows and three columns. What if it had four of each? The board would grow from 81 cells to 256. In **generalized Sudoku**, we can choose any size for the box.

<!-- figure: sizes -->

Suppose each new cell doubled the work. Ten more cells would make the job 1,024 times as hard. That’s exponential growth.

Now start with one step. Raise the budget by 1% for each cell. For a board with $N$ cells, that gives us $1.01^N$ steps. On a standard board, that buys us two steps. But on large enough boards, it pays for the *entire search*, even in the worst case.

The [proof in Lean](../verification/Sudoku/Offset/OffsetSolver.lean) works for 1%, for 0.01%, or for any fixed positive rate you pick. That’s what **subexponential** means here.

There’s a catch. The machine uses [exhaustive search](../verification/Sudoku/Offset/OffsetExhaust.lean) until a box has [$2^{2^{138}}$ rows](../verification/Sudoku/Offset/OffsetCutoff.lean). That covers every puzzle you’ll ever see. The small grids here show how the large-board method works.

## Which bands fit together?

Put a 2 in the top left cell. That one move fills a cell and uses up the 2 in a row, a column and a box. So each move meets [four needs](../verification/Sudoku/SetCoverReduction.lean). A board with 16 cells has 64 needs. If we meet them all in 16 moves, none can repeat.

A cell might have thousands of choices. The solver [tries short lists of guesses](../verification/Sudoku/Offset/OffsetPreHeavy.lean) where the choices pile up. Each list leaves a smaller puzzle to check. Every solution survives in at least one of them.

The solver then [fills each band](../verification/Sudoku/Offset/OffsetCatalog.lean) on its own. Only the columns link one band to the next.

Here’s a [puzzle from the tests](../tests/test_offset_markers.py). Each half has two ways to fill its rows and boxes. Which pair works?

<!-- figure: bands -->

| Band | First row | Second row |
| --- | --- | --- |
| Top A | 2134 | 4312 |
| Top B | 2431 | 1342 |
| Bottom C | 4123 | 3214 |
| Bottom D | 4321 | 1234 |

Only **B and C** fit. Now imagine 100 bands with two choices each. That gives us $2^{100}$ ways to put the board together. Can we check many choices at once?

## Why a square helps

Think of each digit in a band as a request. A 2 in the first column asks for the slot “column 1, digit 2.” A solution fills each slot once.

Picture a table with one row per request and one column per slot. A tool from algebra called a **determinant** sums the ways to match all the rows to distinct columns. Each full match has a sign, plus or minus. The solver squares the determinant so a valid grid counts as one either way.

The clever part is to let many requests [share a list of replies](offset-algorithm.md#packing-the-column-requests). That way we can do the math for the list once. But now a request can get a reply meant for someone else. How do we catch that?

Each slot has an address that starts with a string of bits. A wrong reply can turn a 1 into a 0 here, but it can’t add a 1. So the [first check](../verification/Sudoku/Offset/SimplexOffset.lean) counts the 1s. If the total is right, no bit went missing. That leaves a number called a *tag*.

Say we ask for tag 0 and get 2. The error is +2. A second request asks for 2 and gets 0. The error is −2. Add the errors and they vanish.

<!-- figure: offsets -->

**Square the errors first.** Now each mistake adds four, for a total of eight. No wrong reply can undo another. That’s the [offset trick](../verification/Sudoku/Offset/SimplexOffsetPayload.lean).

The solver puts that sum in the exponent of a polynomial term. In one determinant, a swap like this would turn $x^{20}$ into $x^{28}$. So the wrong matches all move out of the way. The number next to the target power, its *coefficient*, counts the good matches.

## Where does the saving come from?

We need one coefficient. Writing out every term to find it would cost too much. Instead, the solver uses **interpolation**. If you know two points on a line, you can find where it crosses the vertical axis. You don’t have to visit every point along the way.

<!-- figure: interpolation -->

The solver builds a polynomial whose value at zero gives the sum it needs. It picks [special points](offset-algorithm.md#recursion-and-cost) where the work splits in two. At each point, it finds the value, the slope and more terms as needed. These terms tell us how to correct for the split.

This is where the shared lists pay off. The highest power in the polynomial sets how much data we need. Sharing helps [keep that power low](../verification/Sudoku/Offset/SimplexSizeDegree.lean). So a small set of terms at each point gives us the exact answer.

Why does a split help? To pair 100 choices with 100 more, you could check 10,000 pairs. But if the two sides are independent, you can sum 100 terms on each side. Then multiply the sums.

The solver splits both halves again. Each split has a cost. The [key result](../verification/Sudoku/Offset/SimplexRateSharp.lean) shows that the savings win out over all those costs.

## How do we get a solution?

So far we can ask if a solution exists. A [test with remainders](../verification/Sudoku/Offset/OffsetModuli.lean) tells us if the count is zero. If it is, the solver stops and reports that the clues clash.

What if there are two solutions? Try to [rule out one move](../verification/Sudoku/RecoveryProgramSudoku.lean). Can we still solve the puzzle? If so, drop that move for good. If not, we need it.

In this [second puzzle](../tests/test_offset_markers.py), the second cell can hold a 3 or a 4. Drop either one and the other becomes a must.

<!-- figure: recovery -->

| Second cell | Row 1 | Row 2 | Row 3 | Row 4 |
| --- | --- | --- | --- | --- |
| 3 | 2314 | 4132 | 1423 | 3241 |
| 4 | 2413 | 3142 | 1324 | 4231 |

Do this once for each possible move. What’s left is a whole grid. We found it with a series of yes or no questions.

## What did Lean check?

Lean is a program that checks each step of a proof. It checked that one machine works for all sizes and all sets of clues. The [time bound](../verification/Sudoku/Offset/UniformSolver.lean) covers every step, from reading the first clue to writing the last digit.

To our knowledge, this is the first such formal proof for Sudoku. Earlier work on [Set Cover](https://arxiv.org/html/2612.05927v2#S1) already implies a subexponential bound. Compare the two bounds on the log of the run time. The [new bound](../verification/Sudoku/Offset/SimplexRateCompare.lean) saves a factor that grows without limit.

[Mathematical guide](offset-algorithm.md) · [Earlier solvers](../README.md#earlier-solvers) · [Audit targets](../verification/VerifySudoku.lean)
