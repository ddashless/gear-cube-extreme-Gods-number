# Proof

Metric: turning one face by any amount is one move (F, F2, F3 ... F11, U, U2, U'). This is the metric behind the wiki's 17 to 25 HTM.
The source (http://forum.cubeman.org/?q=node/view/561) does not spell it out, but its tables only fit this reading, and we reproduce them.
F and R are 180 degree turns of a side; the slice between it and the opposite side follows by 90 degrees. Turning B or L equals F or R up to rotating the whole puzzle.
Standard stickers only (no stickers on the cog bases). Positions: 8!·8!/2 · 3^8 · 24 = 127,994,801,356,800, confirmed as a group order from the geometric model (model.py).
If each half turn of a side were counted separately, the number would be different. That version is not treated here.

## Argument
1. Ignore the gear twists. That leaves 19,508,428,800 "untwisted" positions. A full search gives distances 0 to 17, equal at every depth to the published table.
2. F, F5 and F9 do the same thing to the untwisted puzzle but add gear twists 1, 2 and 0 (mod 3). The same holds for F2/F6/F10 and F3/F7/F11, and F4, F8 only twist.
   So each side turn lets us add any multiple of one vector (the four gears it twists). The twists solved by a word form the span of its vectors in GF(3)^8.
   Reaching all 3^8 = 6561 twists of a position therefore means that the union of such spans is everything. This is an exact test.
3. **At least 18.** Of the 48,472 untwisted positions at distance 17, 24 do not get all their twists in 17 turns (8 of them miss 24 twists, 16 miss 96).
   That is 1,728 positions that need more than 17. Example: the position solved by `U R2 D F D3 R10 U3 F9 D3 R3 D F2 D F5 U3 F3 D2 R` needs all 18 turns (data/hard.txt lists 48 such positions with solutions).
4. **At most 18.** If all twists of an untwisted position are solved in n turns, all twists of its 12 neighbours are solved in n+1.
   Random seeds were tested exactly at 14 and 15 turns, and marked with their 32 symmetric and inverse images. Spreading the marks to 18 turns left 10,503,646 of the 19.5 billion.
   Those were tested exactly at 18, one per symmetry class unless already covered: 693,864 tests, 0 failures, 0 positions left. No position was sampled or skipped.

1,728 is the count among untwisted distance 17 only. The total number of positions at 18 is not known.

## Checks
- check2.cpp was written separately: plain indexing, all 28 turns applied explicitly, no span argument and no symmetry. It shares only tables.txt (turn tables from model.py).
  It gives the same distance table, the same 24 positions with the same 24 or 96 missing twists, and full coverage for 1,500 other distance-17 positions.
- It also confirmed 160 random entries of the 15-turn table S15. (A larger run of 1,200 was stopped by its time limit without reporting a failure.)
- checkwords.py replayed 1,472 solutions of at most 18 turns, 80 of them for the hardest leftovers, on the geometric model. All solve their scramble. So do 48 for the positions in step 3.
- A second complete run with separately written code agrees on both bounds (26 December 2026): see RECHECK.md. Nobody outside has reviewed this.
- Note on data/hard.txt: it lists sequences without the extra gear-twist amounts. Read literally they reach a different, easier position. Run `python3 checkwords.py data/hard.txt show` for the real ones.
- A bug found on the way: the first version gave F3 a zero twist vector. The symmetry test (symtest.cpp) caught it. It had overstated the hard positions as 7,640; the right number is 24.

## Rerun
    python3 gen.py; python3 units.py          # tables.txt, sym.txt (needs sympy, numpy)
    g++ -O3 -march=native -fopenmp X.cpp -o X  # needs AVX-512 VBMI and GFNI, 13 GB memory for prove2
    ./bfs b; ./ant 17 17                      # step 1; step 3
    ./prove 900 240 240 8 8                   # makes S15
    ./prove2 0 300 3e8 ex 40                  # step 4, about 24 minutes
The S15 table used here (2,438,553,600 bytes, sha256 952fe7a701ef6b24571f9d8f6320bc21d646a16ddbb95df2f493584be9cb73e5) came from prove.cpp,
stopped after two 15-turn rounds, with its table copied from memory (logs/prove_part1.log). It is too big to include. A new run of prove.cpp makes one that serves the same purpose, but not the same bytes.
Logs are in `logs/`, position lists in `data/`.
