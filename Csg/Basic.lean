/-
Copyright (c) 2026 Gabriel Santos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Santos
-/
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Csg.MatrixGame

/-!
# Finite-state concurrent stochastic games

**Status: confirmed by a clean `lake build`.** Builds on `Csg/MatrixGame.lean`, which supplies
`value`.

`CSG` is the concurrent-stochastic-game analogue of `Mdp/Basic.lean`'s `DiscountedMDP`: a kernel
`K` and a reward `r`, but with two independently-chosen actions per step instead of one, since
both players move simultaneously at each state. There is no
discount factor: bounded objectives use backward induction and infinite-horizon objectives use
undiscounted reachability/until, neither of which needs one (`Csg/Discounted.lean` adds one where
a contraction is wanted).

The action types depend on the state: `A1 s` and `A2 s` are the actions the row and the column
player have at `s`, so `K s : A1 s → A2 s → PMF S` is defined exactly on the joint actions that
can be played there, and the stage game at `s` is a `MatrixGame (A1 s) (A2 s)`. A player with
nothing to choose at `s` has a one-element type there. A game whose players have the same
actions in every state is the constant case, `CSG S (fun _ => A1) (fun _ => A2)`.

`CSG.stageGame`/`CSG.stageValue` are the actual point of this file: the per-state, per-continuation
one-shot matrix game that a `Backward_Induction.thy`-style recursion calls at each step, replacing
`DiscountedMDP.bellman v s`'s `Finset.sup'` with a `MatrixGame.value`. Nothing about backward
induction itself (the recursion, `bw_ind_aux`-style, or its correctness) is in this file; that is
`BackwardInduction.lean`.
-/

namespace Csg

/-- A finite-state, finite-action concurrent stochastic game: at each state, the row player
    (minimizer) and column player (maximizer) pick actions `a1`/`a2` simultaneously, and the
    joint action determines both the transition and the immediate reward. This is `DiscountedMDP`
    (`Basic.lean`)'s shape with the single action `a` replaced by an independently-chosen pair
    `(a1, a2)` -- the defining feature of a *concurrent* game, as opposed to a turn-based one.
    The two action types are indexed by the state, so each state has its own action sets.
    `DecidableEq` on the action types plays exactly the role it does for `MatrixGame`: exhibiting a
    nonempty mixed strategy at each state's stage game. -/
structure CSG (S : Type*) (A1 A2 : S → Type*) [Fintype S]
    [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [∀ s, Nonempty (A1 s)] [∀ s, Nonempty (A2 s)]
    [∀ s, DecidableEq (A1 s)] [∀ s, DecidableEq (A2 s)] where
  /-- Transition kernel: `K s a1 a2` is the distribution over next states after the row player
      plays `a1` and the column player plays `a2` simultaneously in state `s`. -/
  K : ∀ s, A1 s → A2 s → PMF S
  /-- Reward for the joint action `(a1, a2)` in state `s`, paid by the row player to the column
      player -- matching `MatrixGame`'s own row-minimizes/column-maximizes convention. -/
  r : ∀ s, A1 s → A2 s → ℝ

variable {S : Type*} {A1 A2 : S → Type*} [Fintype S]
  [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [∀ s, Nonempty (A1 s)] [∀ s, Nonempty (A2 s)]
  [∀ s, DecidableEq (A1 s)] [∀ s, DecidableEq (A2 s)]

namespace CSG

variable (C : CSG S A1 A2)

/-- Expected value of `v` one step after the joint action `(a1, a2)` in state `s`. Corresponds
    exactly to `DiscountedMDP.expect` (`Basic.lean`), specialised to two independent action
    coordinates instead of one. -/
noncomputable def expect (s : S) (a1 : A1 s) (a2 : A2 s) (v : S → ℝ) : ℝ :=
  ∑ s', (C.K s a1 a2 s').toReal * v s'

/-- The one-shot matrix game played at state `s` against continuation value `v`: the row player's
    `a1` and the column player's `a2` are chosen simultaneously, and the payoff is the immediate
    reward plus the expected continuation value -- the per-state aggregation step that replaces
    `DiscountedMDP.bellman`'s `Finset.sup'` for concurrent games. -/
noncomputable def stageGame (s : S) (v : S → ℝ) : MatrixGame (A1 s) (A2 s) where
  A a1 a2 := C.r s a1 a2 + C.expect s a1 a2 v

/-- The value of state `s`'s stage game against continuation `v` -- what a
    `Backward_Induction.thy`-style recursion calls at each step, in place of
    `DiscountedMDP.bellman v s`. Existence and well-definedness are free: `stageGame` is always a
    genuine finite zero-sum matrix game (`MatrixGame.exists_optimal_strategies` needs nothing
    beyond finiteness/nonemptiness of the action types, already assumed throughout), so `.value`
    is always defined, with no side condition on `v`. -/
noncomputable def stageValue (s : S) (v : S → ℝ) : ℝ := (C.stageGame s v).value

end CSG

end Csg
