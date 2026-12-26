# Second run with separately written code

**Result: the second run agrees. God's number is 18** in the wiki's HTM (one face turned by any amount is one move).
- Upper bound 18: PROVED by a second complete run with separately written code. Every position is covered; nothing was sampled or skipped.
- Lower bound 18: PROVED again. All 48 positions in data/hard.txt, and the example in PROOF.md, have no solution of 17 moves.
- Not reviewed by anyone outside.

## Metric and turn definitions
- The wiki lists 17 to 25 and does not define a move. The source post (http://forum.cubeman.org/?q=node/view/561) does not either, but its tables have 4 positions at depth 1 in phase 1 and 12 in phase 2. That only fits "any amount of one face is one move".
- The turns were written from the puzzle's geometry. They give 1, 29, 487, 6,497, 80,924 and 919,129 positions within 0 to 5 moves. The first program's tables.txt gives the same numbers.
- The counts without gear twists, up to 7 moves, equal the published table.

## How the upper bound was covered
1. Ignore gear twists: 19,508,428,800 groups of 6,561 positions. The twists a move sequence can reach form a linear space, so a group is "full" when those spaces together contain all 6,561.
2. Split by the subgroup <U, D, F2, R2> into 15,120 blocks, or 1,210 after 16 symmetries (1,561,190,400 groups).
3. In every block, list all move sequences up to 12 moves or more, then extend inside the subgroup to 18. This marks groups full at 17 and at 18. It can only miss solutions, never invent them.
4. A group is also done if a symmetric image or its inverse is full at 18, or if any neighbour of it or of its inverse is full at 17.
5. That left 1,461,571 groups. Deeper searches cut this to 2,818. A different program (tail.cpp, 9 moves from each end) then found explicit sequences of at most 18 moves for all 2,818. 0 left.

## Checks
- All sequences for the 2,818 groups were replayed with real turn amounts on the full puzzle in Python: all reach all 6,561 twists.
- 40,000 random groups were solved directly by tail.cpp, without the block results. All full, all replayed.
- Position counts summed over the blocks match brute force at depths 0 to 5.
- Symmetry and inverse formulas tested on 200,000 random sequences.

## Comparison with PROOF.md (read only after the run finished)
- Same: ignoring twists, the linear-space argument, and "full at n makes neighbours full at n+1". Both runs reached these separately, but an error in that shared reasoning would affect both. The Python replay and the first run's check2.cpp do not use it for the positions they cover.
- Different: the first run spread from random seeds tested at 14 and 15 moves, then tested 693,864 leftovers one by one. this run searched whole blocks and used no seeds. No code was shared.
- The 24 hardest groups agree in detail: 8 miss 24 twists at 17 moves and 16 miss 96.
- No error found in the first proof.
- data/hard.txt lists sequences without the extra gear-twist amounts. Run `python3 checkwords.py data/hard.txt show` for the real ones. Read literally they reach a different, easier position.

## Mistakes made on the way, and what caught them
- The solver first reused old data from the previous block and claimed too much. Odd run times gave it away. All results above come from after the fix.
- The replay script first reported false failures, because it did not allow a twist-only turn (F4 or F8) to be left out.

## Not checked
- How many positions need 18 moves.
- The version that counts each half turn of a side as one move.

## Files
recheck/: gx.h, solve.cpp, combine.cpp, tail.cpp, low.cpp, replay.py, logs, and the block results (bm.tar.xz, unpack it here with `tar xf bm.tar.xz`).
Rerun: `./reps > reps.txt; mkdir bm; BUD=3e7 ./solve reps.txt 12 18 p1.out; bash loop.sh` (repeat loop.sh if stopped), then `./tail open.txt tail_open.out 120` and `python3 replay.py`. Needs AVX-512 and about 6 GB of memory. The deeper searches took about 4 hours on 4 cores, but tail.cpp is far faster on leftovers and should be used earlier.
