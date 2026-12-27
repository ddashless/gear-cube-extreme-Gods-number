# Gear Cube Extreme: God's number is 18

Turning one face by any amount counts as one move (F, F2 ... F11, U, U2, U'). The [speedsolving wiki](https://www.speedsolving.com/wiki/index.php/God%27s_Algorithm) lists 17 to 25 for this metric (read on 26 December 2026), from [this post](http://forum.cubeman.org/?q=node/view/561).

**Status.** This is a computer proof. Nobody outside has reviewed it. The programs, the Lean files and this text were written with an AI system.

- [PROOF.md](PROOF.md): the argument, the checks and how to run it
- [RECHECK.md](RECHECK.md): a second complete run with separately written code, in `recheck/`
- [lean/README.md](lean/README.md): a proof of the 18 in Lean 4, with no search result assumed

| Step | Evidence |
|---|---|
| At least 18 | Exact search by separate programs. They agree on the 24 hardest arrangements, and all 48 listed positions have no solution of 17 |
| At most 18 | Two complete runs, no sampling, no position left. No code was shared |
| Exactly 18, in Lean 4 | **Proved in Lean with no search result assumed.** The two searches run as compiled code through `native_decide`, so the proof also trusts Lean's compiler. The proof that the search programs are correct is checked by the kernel alone |

The two runs for "at most 18" use the same idea: ignore the gear twists, then show that all twists are reached, and pass that on to neighbouring positions.
A mistake in that shared reasoning would affect both. The solutions that were replayed turn by turn do not depend on it, but they cover only part of the positions.
The Lean proof checks this reasoning separately, with its own searches and without using the puzzle's symmetries.
The number of positions that need 18 moves is not known.
