# Gear Cube Extreme: God's number is 18

Turning one face by any amount counts as one move (F, F2 ... F11, U, U2, U'). The [speedsolving wiki](https://www.speedsolving.com/wiki/index.php/God%27s_Algorithm) lists 17 to 25 for this metric (read on 26 December 2026), from [this post](http://forum.cubeman.org/?q=node/view/561).

**Status.** This is a computer proof. Nobody outside has reviewed it. The programs, the Lean files and this text were written with an AI system.

- [PROOF.md](PROOF.md): the argument, the checks and how to run it
- [RECHECK.md](RECHECK.md): a second complete run with separately written code, in `recheck/`
- [lean/README.md](lean/README.md): what Lean checks and what is assumed. The 18 is not proved outright in Lean

| Step | Evidence |
|---|---|
| At least 18 | Exact search by separate programs. They agree on the 24 hardest arrangements, and all 48 listed positions have no solution of 17 |
| At most 18 | Two complete runs, no sampling, no position left. No code was shared |
| Exactly 18, in Lean 4 | **Conditional.** Lean checks the gear-twist argument, and that the hard position can be solved in 18. Both searches are assumed, and so is the use of the puzzle's symmetries |

Both runs use the same idea: ignore the gear twists, then show that all twists are reached, and pass that on to neighbouring positions.
A mistake in that shared reasoning would affect both. The solutions that were replayed turn by turn do not depend on it, but they cover only part of the positions.
The number of positions that need 18 moves is not known.
