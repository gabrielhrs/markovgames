/-
Copyright (c) 2026 Gabriel Santos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Santos
-/
import Csg.Basic

/-!
# Bounded reachability for concurrent stochastic games

**Status: confirmed by a clean `lake build`.** The general step-bounded reachability operator,
which `Csg/RockPaperScissors.lean` instantiates. Builds on `Csg/Basic.lean` (`CSG.stageValue`).

`reachBounded goal k s`: the value, at state `s`, of reaching a `goal` state within `k` steps,
played optimally by both players (row minimising, column maximising, `MatrixGame.lean`'s own
convention). This is the *opposite* of the row-maximises/column-minimises convention the FMSD
paper uses, and is deliberately not threaded through the rest of the project as a sign flip -- so
whichever player benefits from reaching `goal` is the *column* player here, regardless of which
paper-side "player 1"/"player 2" label it carries in a given property. This computes plain
step-bounded reachability, `F<=k goal` (equivalently `rPATL`'s `Pmax=? [true U<=k goal]`), the
shape of the property in the rock-paper-scissors example.

Structurally this is `bwInd` (`BackwardInduction.lean`) with one real difference: `bwInd` has no
notion of a goal at all, so its only per-step choice is "play the stage game." `reachBounded` folds
a goal-absorption check into *every* level, not just the base case -- a `goal` state is worth `1`
immediately, at any budget, rather than needing the recursion to "discover" that through the stage
game (which it never could: a state's transition kernel has no way to know it *is* the goal). This
is the structural fact that will let a truly absorbing target state (self-looping, reward `0`) end
up with value exactly `1` at every step count, once a concrete example is built over this.
-/

namespace Csg
namespace CSG

variable {S : Type*} {A1 A2 : S → Type*} [Fintype S]
  [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [∀ s, Nonempty (A1 s)] [∀ s, Nonempty (A2 s)]
  [∀ s, DecidableEq (A1 s)] [∀ s, DecidableEq (A2 s)]
variable (C : CSG S A1 A2)

/-- **Bounded reachability.** `reachBounded goal k s` is the value, at state `s`, of reaching a
    `goal` state within `k` steps. `0` steps taken: only already-`goal` states count (`F<=0 goal`
    is `goal` itself). `k + 1` steps available: a `goal` state is worth `1` immediately
    (absorption, regardless of remaining budget); any other state plays its stage game
    (`CSG.stageGame`/`stageValue`) against the `k`-budget continuation. Always defined for every
    `k` and every `goal`: `CSG.stageValue` needs no side condition, same as `bwInd`. -/
noncomputable def reachBounded (goal : S → Prop) [DecidablePred goal] : ℕ → S → ℝ
  | 0 => fun s => if goal s then 1 else 0
  | k + 1 => fun s => if goal s then 1 else C.stageValue s (reachBounded goal k)

@[simp] theorem reachBounded_zero (goal : S → Prop) [DecidablePred goal] (s : S) :
    C.reachBounded goal 0 s = if goal s then 1 else 0 := rfl

theorem reachBounded_succ (goal : S → Prop) [DecidablePred goal] (k : ℕ) (s : S) :
    C.reachBounded goal (k + 1) s =
      if goal s then 1 else C.stageValue s (C.reachBounded goal k) := rfl

/-- A `goal` state is worth `1` at *every* step budget, not just `0` -- the whole point of folding
    the absorption check into every level rather than only the base case. -/
theorem reachBounded_of_goal (goal : S → Prop) [DecidablePred goal] (k : ℕ) {s : S}
    (hs : goal s) : C.reachBounded goal k s = 1 := by
  cases k with
  | zero => rw [reachBounded_zero, ite_eq_left hs]
  | succ k => rw [reachBounded_succ, ite_eq_left hs]

end CSG
end Csg
