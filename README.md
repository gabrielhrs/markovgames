# markovgames

A Lean 4 / Mathlib formalization of algorithms and certificates for Markov
decision processes (MDPs) and their generalization to concurrent stochastic
games (CSGs). Work in progress.

The repository has three parts:

- **`Mdp/`** — a direct Lean 4 port of the single-player theory: Bellman
  operators, value iteration, and policy iteration for MDPs, following the
  Isabelle/HOL development cited below.
- **`Csg/`** — a from-scratch formalization of the multi-player
  generalization (concurrent stochastic games), including matrix-game
  values, backward induction for bounded objectives, quantitative
  reachability/until/reward-until/safety/Büchi/co-Büchi operators for the
  infinite-horizon case, discounted games with value iteration and an error
  bound, qualitative (sure/almost-sure/limit-sure) winning-region
  algorithms for safety/reachability/co-Büchi/Büchi objectives, coalitions
  for games with any number of players, and fixed-point-certificate
  combinators (both exact-pinning and interval/sandwiched forms) for
  verifying computed values against those operators without re-deriving
  the operators' own correctness.
- **`Comp/`** — the computational layer. Games and models are given as
  rational data, answers are found by searches run with `#eval`, and each
  answer is checked by the Lean kernel against a decidable certificate.
  What is concluded is a theorem about the real-valued game of `Csg/` that
  the data denotes.

`Mdp` is nested inside `Csg` mathematically (an MDP is a one-player CSG),
but the two are kept as sibling Lean libraries here because `Mdp` is a
port of existing, published work and `Csg` is new material built on top
of it — the split is about provenance, not about the underlying theory.
`Comp` imports both, and neither imports `Comp`: the specification does
not depend on anything done for the sake of computation.

## Building

The toolchain is pinned in `lean-toolchain`. `lake build` builds the three
libraries. The worked instances in `Comp/` print the output of their
searches during the build, next to the literal tables the kernel checks.

There is no `sorry` and no `native_decide` in the three libraries. The
checks in `Comp/` are closed by `decide`, `decide +kernel` or `norm_num`,
none of which trusts compiled code.

## Status

The `Mdp`
line (value iteration, policy iteration) is done, confirmed against a
hand-solved closed form. The `Csg` line's zero-sum (two-coalition,
competing) theory is done and validated end to end: bounded objectives via
backward induction, and infinite-horizon reachability/until/reward-until/
safety objectives via monotone fixed-point operators plus certificate
combinators (exact-pinning and interval/sandwiched forms) — every piece of
routing checked against at least one worked instance, from the classic
small examples (matching pennies, rock-paper-scissors) up to a real,
published, third-party model (PRISM-games' intrusion-detection case study,
independently cross-checked against a live PRISM-games run). The
Büchi/co-Büchi (`◇□`/`□◇`) fixed-point-of-a-fixed-point operators are done
too, following de Alfaro and Majumdar above, with a worked instance
(`ConcurrentCoBuchiExample.lean`, their own Example 3 / Fig. 1) confirming
their paper's own point: the MDP shortcut of reducing a Büchi/co-Büchi
condition to plain reachability of the almost-surely-winning set fails for
genuinely concurrent games.

The qualitative line (`Csg/QualitativeSure.lean`,
`Csg/QualitativeAlmostSure.lean`, `Csg/QualitativeLimitSure.lean`) is done
too: sure/almost-sure/limit-sure winning regions for all four objective
shapes (safety `G`, reachability `F`, co-Büchi `FG`, Büchi `GF`), ported
from PRISM-games' own `explicit/CSGModelChecker.java`. Validated against a
worked instance (`Csg/Skirmish.lean`/`Csg/SkirmishProperties.lean`, the
plain SKIRMISH game LICS 2000 itself uses to demonstrate the
sure/almost-sure-vs-limit-sure divergence): all 14 `sure`/`almost`/`limit`
facts, plus the three Büchi facts, from PRISM-games' own
`skirmish.prism.props` test fixture are reproduced exactly, covering both
headline divergences (reachability and Büchi) the original LICS 2000
paper is about.

Also in `Csg/`:

- **Discounted games** (`Csg/Discounted.lean`,
  `Csg/DiscountedValueIteration.lean`): the Shapley operator as a
  contraction, its fixed point, and value iteration with an explicit error
  bound.
- **Coalitions** (`Csg/Coalition.lean`, `Csg/CoalitionComplement.lean`,
  `Csg/CoalitionComplementReach.lean`): games with any number of players,
  reduced to the two-sided game for a coalition, and the identity
  `⟨⟨C⟩⟩P_min = ⟨⟨Cᶜ⟩⟩P_max` for reachability.
- **Matrix games** (`Csg/MatrixGame.lean`, `Csg/MatrixGameRestrict.lean`):
  the value as a linear program, certificates by a pair of strategies, and
  invariance of the value under duplicated actions.
- **Bounds on the reachability value** (`Csg/ReachConverge.lean`,
  `Csg/ReachZero.lean`, `Csg/ReachCap.lean`): convergence of the iterates
  from below, value `0` where the minimising player can surely avoid the
  target, and two ways of lowering an upper bound that keep it an upper
  bound.

### The computational layer

`Comp/` runs the algorithms that `Csg/` specifies, on games given as
rational data. A search proposes an answer under `#eval`, its output is
pasted into the file as literal data, and the kernel checks it. Nothing
about a search is proved or assumed: a wrong entry makes a check fail and
cannot make a theorem false.

- **Stage games and models.** A pair of rational strategies certifies the
  value of a matrix game exactly, and one strategy alone a bound
  (`Comp/MatrixGameQ.lean`). A model is a list of states with sparse
  transitions, and its stage games are solved on each state's enabled
  actions (`Comp/ModelData.lean`, `Comp/ModelDataStage.lean`).
- **Objectives.** The question asked of a model is a separate object, with
  a relation saying what counts as an answer (`Comp/Objective.lean`): an
  exact region for a qualitative objective, a vector with an error bound
  for a discounted value, an interval for reachability.
- **Reachability bounds.** A lower run checked step by step and an upper
  vector that the operator maps below itself give an interval around the
  value (`Comp/ReachBounds.lean`). Where iterating from above stalls, a
  deflation search finds the upper vector (`Comp/ReachDeflate.lean`), and
  `Csg/ReachCap.lean` proves its step sound.
- **Any number of players.** A model has players, who idle where they have
  no action, and a coalition turns it into the two-sided game a zero-sum
  question is solved on (`Comp/GameData.lean`).

Worked instances include a state of value `1` that cannot be won almost
surely (`Comp/HideOrRunDataQ.lean`), a game whose value is certified to
within `1/100` although the upper iteration does not move
(`Comp/HideTwiceQ.lean`), and one three-player model answered for three
coalitions (`Comp/GateKeeperG.lean`).

Not yet done: a coalition named in the objective itself, labels and named
reward structures, an importer for models built by PRISM-games, and
equilibria for objectives that are not zero-sum.

## Credits

This is an independent reformalization in Lean 4, inspired by and citing
the following prior work. It does not incorporate their source code, so no
licensing terms are inherited from them — only their mathematical content
and, in the case of the AFP entries, their proof strategy for the ported
`Mdp/` material.

**The ported MDP theory** (`Mdp/`) follows:

- Maximilian Schäffeler and Mohammad Abdulaziz,
  ["Verified Algorithms for Solving Markov Decision Processes"](https://www.isa-afp.org/entries/MDP-Algorithms.html),
  Archive of Formal Proofs, 2021.
- Maximilian Schäffeler and Mohammad Abdulaziz,
  ["Markov Decision Processes with Rewards"](https://www.isa-afp.org/entries/MDP-Rewards.html),
  Archive of Formal Proofs, 2021.

**The CSG mathematics** (`Csg/`) formalizes definitions and results from:

- Marta Kwiatkowska, Gethin Norman, David Parker, and Gabriel Santos,
  ["Automatic Verification of Concurrent Stochastic Systems"](https://link.springer.com/article/10.1007/s10703-020-00356-y),
  Formal Methods in System Design, vol. 58, 2021.
- Luca de Alfaro and Rupak Majumdar,
  ["Quantitative Solution of Omega-Regular Games"](https://doi.org/10.1016/j.jcss.2003.07.009),
  Journal of Computer and System Sciences, vol. 68, no. 2, 2004, pp. 374-397. The source for
  `Csg/BuchiOp.lean`/`Csg/CoBuchiOp.lean`'s Büchi/co-Büchi Bellman operators (eq. (4)/(5)) and
  `Csg/ConcurrentCoBuchiExample.lean`'s worked instance (Example 3 / Fig. 1, p. 395).
- Luca de Alfaro and Thomas A. Henzinger,
  ["Concurrent Omega-Regular Games"](https://ieeexplore.ieee.org/abstract/document/855763/),
  LICS 2000. The source for the sure/almost-sure/limit-sure mode distinction and the qualitative
  winning-region algorithms in `Csg/QualitativeSure.lean`, `Csg/QualitativeAlmostSure.lean`, and
  `Csg/QualitativeLimitSure.lean`, and for the plain SKIRMISH game (`Csg/Skirmish.lean`) used as
  this line's worked instance. The qualitative operators themselves (`G`, `SF`, `SFG`, `SGF`,
  `A`, `B`, `Apre1`, `AF`, `AGF`, `AFpre1`, `AFG`, `Lpre1`, `LF`, `LGF`, `LFpre1`, `LFG`) are
  ported method-by-method from PRISM-games' own `explicit/CSGModelChecker.java`, and the
  SKIRMISH worked instance is checked directly against PRISM-games' own test fixture,
  `prism-tests/functionality/verify/csgs/qualitative/skirmish.prism`/`.props` — no PRISM-games
  source code is incorporated, only its published algorithm structure and test results, same as
  every other prior work cited here.
- Lloyd S. Shapley, "Stochastic Games", Proceedings of the National Academy of Sciences,
  vol. 39, no. 10, 1953, pp. 1095-1100. The source for the discounted operator of
  `Csg/Discounted.lean` and its contraction argument.
- Luca de Alfaro, Thomas A. Henzinger, and Orna Kupferman, "Concurrent Reachability Games",
  Theoretical Computer Science, vol. 386, no. 3, 2007, pp. 188-217. The source for the
  hide-or-run game of `Comp/HideOrRunQ.lean` and `Comp/HideOrRunDataQ.lean`.

**The certificate-combinator methodology** (the "automate only the
assembly of a candidate fixed point into a correctness proof, not the
discharge of its side conditions" pattern used throughout `Csg/`) follows
the approach of:

- Krishnendu Chatterjee, Tim Quatmann, Maximilian Schäffeler,
  Maximilian Weininger, Tobias Winkler, and Daniel Zilken,
  ["Fixed Point Certificates for Reachability and Expected Rewards in MDPs"](https://link.springer.com/chapter/10.1007/978-3-031-90653-4_7)
  (reachcert), TACAS 2025.

**The upper bounds on a reachability value** (`Csg/ReachCap.lean`,
`Comp/ReachDeflate.lean`, and the instances `Comp/HideRunSlipQ.lean` and
`Comp/HideTwiceQ.lean`) take the idea of capping a set of states by its
best exit from the following two papers. The second is also the source of
the hide-run-or-slip example of `Comp/HideRunSlipQ.lean`.

- Edon Kelmendi, Julia Krämer, Jan Křetínský, and Maximilian Weininger,
  ["Value Iteration for Simple Stochastic Games: Stopping Criterion and Learning Algorithm"](https://arxiv.org/abs/1804.04901),
  CAV 2018.
- Marta Grobelna, Jan Křetínský, and Maximilian Weininger,
  ["Stopping Criteria for Value Iteration on Concurrent Stochastic Reachability and Safety Games"](https://arxiv.org/abs/2505.21087),
  2025.

The exit value used here is defined from what the fixed-point check needs
and is not claimed to be the one of either paper.
