# Lean proof: God's number of the Gear Cube Extreme is 18

One move turns one face by any amount.

    theorem GearCube.gods_number_18 : GodsNumberIs 18

The theorem has no hypotheses: **no search result is assumed**. Every position can be solved in 18 moves, and one position needs all 18.

## What has to be trusted

The searches are too large for Lean's kernel, so this is **not** a kernel-only proof.
Three facts are checked with `native_decide`: Lean compiles the program, runs it, and accepts the answer.

| Fact | What the program does |
|---|---|
| `tables_checked` | checks the move tables that the searches use |
| `upper_search` | the search behind "at most 18" |
| `lower_search` | the search behind "at least 18" |

So the result relies on Lean's kernel and also on Lean's compiler, its runtime (with the GMP number library), and the C compiler that comes with Lean.
Lean reports this as the axiom `Lean.ofReduceBool`. The other axioms are the three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no axiom of our own.

Everything else is checked by the kernel alone. In particular, these two theorems say that the programs are right, and they do not use `native_decide`:

- `at_most_18_of_search`: if the tables pass and the upper search says yes, 18 moves are always enough.
- `at_least_18_of_search`: if the tables pass and the lower search says yes, the position needs at least 18 moves.

A reader also has to check that `GearCube/Defs.lean` describes the real puzzle.
In it, turning the back or left face counts as turning the front or right face, because the two differ only by rotating the whole puzzle.

## How it works

Leave out the gear twists, and 19,508,428,800 "untwisted" positions remain.

**A sequence can cover all twists at once.** Turning a side 4 more small steps leaves the untwisted position alone and changes only twists.
If the side turns of a sequence span all 3^8 twists, the sequence can be bent to solve its untwisted position with any twists.

**At most 18.**
1. Generate about 270 million sequences of 14 moves with that property, and mark the position that each one solves and the one that it makes.
2. Spread the marks to all neighbours four times. A position marked after `k` spreads can be solved in `14 + k` moves.
3. 24,774 positions are left. `Words.lean` lists a sequence of at most 18 moves for each. A separate program found them, and Lean tests every one.
4. Check that every position is marked.

No symmetry of the puzzle is used.

**At least 18.** The hard position is the inverse of `U R2 D F D3 R10 U3 F9 D3 R3 D F2 D F5 U3 F3 D2 R`.
Searching from both ends finds every sequence of at most 17 moves that solves it up to twists.
For each one, the program finds a weighted sum of the twists that no bending can change and that is not zero, so the twists are never solved.

## Files

| File | Content |
|---|---|
| `Defs.lean` | the puzzle, and what "God's number is 18" means |
| `Twist.lean`, `Cover.lean` | how bending a sequence changes twists; the hard position and its solution |
| `Tables.lean`, `Search.lean` | the programs |
| `Index.lean`, `Rows.lean`, `Span.lean` | what the tables, the spreading and the span test mean |
| `Upper.lean`, `Lower.lean` | the two correctness theorems |
| `Words.lean` | the 24,774 sequences |
| `Main.lean` | the three runs and the final theorem |

## Is it the same puzzle as in our programs?

This was tested, not proved. `check/compare.py` compares the Lean puzzle with `model.py` for the four smallest turns and the hard position.
All 46 stickers agree. After `lake build`, with `model.py` in the folder above this one:

    lake env lean check/stickers.lean > stickers.txt
    python3 check/compare.py .. stickers.txt

## Build

Install [Lean](https://lean-lang.org) through `elan`, then:

    lake build

It took 76 minutes on 4 processors with 15 GB of memory. Nearly all of that is the two searches; use a machine with at least 15 GB. No library is needed.
The version is fixed in `lean-toolchain` (4.10.0); newer versions have not been tried.
