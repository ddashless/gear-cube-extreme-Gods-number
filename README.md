# Gear Cube Extreme: God's number is 18

Turning one face by any amount counts as one move (F, F2 ... F11, U, U2, U').

| Metric | Bound | Previously listed | Here | Proof | In Lean 4 |
|---|---|---|---|---|---|
| Face turns | upper | 25 | **18** | [PROOF.md](PROOF.md) | yes, no search result assumed; Lean's compiler is trusted too ([lean](lean/README.md)) |
| Face turns | lower | 17 | **18** | [PROOF.md](PROOF.md) | yes, in the same way |

The listed bounds are from the [speedsolving wiki](https://www.speedsolving.com/wiki/index.php/God%27s_Algorithm) (read on 26 December 2026), which gives [this post](http://forum.cubeman.org/?q=node/view/561) as its source. See [Credits](#credits). There is only one metric here, so the files are not split into folders by metric.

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

## Credits

Names are the ones shown on the posts. None of these people took part in this work or has reviewed it.

- **The previous upper bound of 25**: the [post on forum.cubeman.org](http://forum.cubeman.org/?q=node/view/561). The copy we could read shows no author. It credits **Michael Gottlieb** with the idea of cancelling moves between its two phases, which is not used here. We used the post to find out what counts as a move, and checked our tables against its tables.
- **Jaap Scherphuis**: how the puzzle works ([his page](https://www.jaapsch.net/puzzles/gearcube2.htm)).
- **Herbert Kociemba**, **Tomas Rokicki**, **Morley Davidson** and **John Dethridge**: handling whole blocks of positions at once, known from their work on the [3x3x3](https://www.cube20.org/). It is background to the method here.

Leaving out the gear twists first and then covering all twists with many sequences was worked out for this project without a source. Someone may have published it before. All programs were made for this project. No code or tables were copied.
