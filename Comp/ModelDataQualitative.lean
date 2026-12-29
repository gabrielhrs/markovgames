/-
Copyright (c) 2026 Gabriel Santos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Santos
-/
import Comp.ModelData
import Comp.QualBridge

/-!
# The qualitative line, for a model given as data

`Comp/QualOps.lean` has the qualitative operators over an arbitrary support function, and
`Comp/QualBridge.lean` proves them correct for any support function that is the kernel's. This file
connects a `ModelData` to both, and it does two things.

**It supplies the support.** `support_toCSG` says that `supportOf` -- a transition's successors,
read off the keys of its sparse distribution -- is the support of the game the model denotes. That
is the one hypothesis `Comp/QualBridge.lean` asks for, so every operator and every loop of
`Comp/QualOps.lean`, applied to `d.supportOf hs`, is the corresponding operator or fixed point of
the model's `CSG`. Nothing is restated per operator.

The action types of that game at a state are the actions the state lists (`ModelData.Act1`,
`ModelData.Act2`), so the operators' quantifiers over actions range over a state's own actions and
cost `|Act1 s| · |Act2 s|` at `s`.

It is also where the rationals stop. `supportOf` is `ℕ` data, so the kernel reduces everything
built on it whatever the weights are; the three rational conditions (`Nonneg`, `Nonzero`,
`Stochastic`) are discharged once per model and are used here and nowhere above.

**It states the entry points.** Each `answers_*_of_fix` takes one equality, naming the region the
loop returned, and concludes `Comp/Objective.lean`'s `Answers`. Each `answers_*_of_data` is the
counted form: iteration counts and fixed-point observations, for exhibiting a descent one step at
a time. Single counted steps are `Comp/QualBridge.lean`'s `_of_iter` lemmas, applied with
`support_toCSG`.

**Not here:** the `ω`-regular shapes (`SF`, `SFG`, `SGF`, `AGF`, `LGF`, `AFG`, `LFG`), which are
the same operators at greater nesting depth.
-/

namespace Comp

namespace ModelData

variable (d : ModelData)

/-! ## The support -/

/-- **`supportOf` is the support of the game the model denotes.** The hypothesis every theorem of
    `Comp/QualBridge.lean` takes, and the only place the rational conditions are used: `Nonneg` and
    `Nonzero` make a support readable from a distribution's keys, and `Stochastic` makes the model
    a game at all. -/
theorem support_toCSG (hs : d.Shape) (h2 : d.Stochastic) (hnz : d.Nonzero) (s : Fin d.nStates)
    (a1 : d.Act1 s) (a2 : d.Act2 s) :
    ((d.toCsgQ.toCSG (d.wellFormed hs h2)).K s a1 a2).support
      = (↑(d.supportOf hs s a1 a2) : Set (Fin d.nStates)) := by
  rw [CsgQ.toCSG_support, d.supportF_eq hs h2.nonneg hnz]

/-! ## The entry points

A model, an objective and a computed region, in one term. The caller names the region and says, by
one decidable check, that it is what the loop returned; no iteration count and no fixed-point
check, because the loops stop on their own and are proved to. -/

/-- **Sure safety from a model.** -/
theorem answers_sureSafe_of_fix (hs : d.Shape) (h2 : d.Stochastic) (hnz : d.Nonzero)
    (safe c : Finset (Fin d.nStates)) (hc : Qual.gRegion (d.supportOf hs) safe = c) :
    d.toCsgQ.Answers (d.wellFormed hs h2) (Objective.sureSafe safe) (Answer.region c) := by
  subst hc
  exact .sureSafe (Qual.G_eq_coe_gRegion (d.toCsgQ.toCSG (d.wellFormed hs h2)) (d.supportOf hs)
    (d.support_toCSG hs h2 hnz) safe)

/-- **Almost-sure reachability from a model.** -/
theorem answers_almostReach_of_fix (hs : d.Shape) (h2 : d.Stochastic) (hnz : d.Nonzero)
    (b c : Finset (Fin d.nStates)) (hc : Qual.afRegion (d.supportOf hs) b = c) :
    d.toCsgQ.Answers (d.wellFormed hs h2) (Objective.almostReach b) (Answer.region c) := by
  subst hc
  exact .almostReach (Qual.AF_eq_coe_afRegion (d.toCsgQ.toCSG (d.wellFormed hs h2))
    (d.supportOf hs) (d.support_toCSG hs h2 hnz) b)

/-- **The value-1 set of a model**: the states from which the row player reaches `b` with
    probability arbitrarily close to one. -/
theorem answers_limitReach_of_fix (hs : d.Shape) (h2 : d.Stochastic) (hnz : d.Nonzero)
    (b c : Finset (Fin d.nStates)) (hc : Qual.lfRegion (d.supportOf hs) b = c) :
    d.toCsgQ.Answers (d.wellFormed hs h2) (Objective.limitReach b) (Answer.region c) := by
  subst hc
  exact .limitReach (Qual.LF_eq_coe_lfRegion (d.toCsgQ.toCSG (d.wellFormed hs h2))
    (d.supportOf hs) (d.support_toCSG hs h2 hnz) b)

/-! ## The counted entry points

The same three answers from iteration counts and fixed-point observations, which is how a descent
is exhibited one step at a time. `hy` in the two reachability forms is the outer descent, built
from `Qual.AF_le_univ` or `Qual.LF_le_univ` by one `Qual.AF_le_of_iter` or `Qual.LF_le_of_iter` per
step. -/

/-- Sure safety, counted: `n` steps of the descent reach `c`, and `c` is fixed. -/
theorem answers_sureSafe_of_data (hs : d.Shape) (h2 : d.Stochastic) (hnz : d.Nonzero)
    (safe c : Finset (Fin d.nStates)) (n : ℕ)
    (hiter : (Qual.gStep (d.supportOf hs) safe)^[n] Finset.univ = c)
    (hfix : Qual.gStep (d.supportOf hs) safe c = c) :
    d.toCsgQ.Answers (d.wellFormed hs h2) (Objective.sureSafe safe) (Answer.region c) :=
  .sureSafe (Qual.G_eq_coe_of_fixed (d.toCsgQ.toCSG (d.wellFormed hs h2)) (d.supportOf hs)
    (d.support_toCSG hs h2 hnz) safe c n hiter hfix)

/-- Almost-sure reachability, counted: the middle chain at `y` returns `y` in `m` steps, and the
    outer descent has reached `y`. -/
theorem answers_almostReach_of_data (hs : d.Shape) (h2 : d.Stochastic) (hnz : d.Nonzero)
    (b y : Finset (Fin d.nStates)) (m : ℕ)
    (hiter : (Qual.afStep (d.supportOf hs) b y)^[m] ∅ = y)
    (hfix : Qual.afStep (d.supportOf hs) b y y = y)
    (hy : (d.toCsgQ.toCSG (d.wellFormed hs h2)).AF ↑b ≤ (↑y : Set (Fin d.nStates))) :
    d.toCsgQ.Answers (d.wellFormed hs h2) (Objective.almostReach b) (Answer.region y) :=
  .almostReach (Qual.AF_eq_coe_of_iter (d.toCsgQ.toCSG (d.wellFormed hs h2)) (d.supportOf hs)
    (d.support_toCSG hs h2 hnz) b y m hiter hfix hy)

/-- Limit-sure reachability, counted. `hlw` says `k` steps of the innermost climb reach a fixed
    point at every region and state, which over all regions is `2 ^ |S| · |S|` instances; the loop
    form asks for none of it. -/
theorem answers_limitReach_of_data (hs : d.Shape) (h2 : d.Stochastic) (hnz : d.Nonzero) (k : ℕ)
    (b y : Finset (Fin d.nStates)) (m : ℕ)
    (hlw : ∀ x s, Qual.lStep (d.supportOf hs) x y s ((Qual.lStep (d.supportOf hs) x y s)^[k] ∅)
      = (Qual.lStep (d.supportOf hs) x y s)^[k] ∅)
    (hiter : (Qual.mid (d.supportOf hs) k b y)^[m] ∅ = y)
    (hfix : Qual.mid (d.supportOf hs) k b y y = y)
    (hy : (d.toCsgQ.toCSG (d.wellFormed hs h2)).LF ↑b ≤ (↑y : Set (Fin d.nStates))) :
    d.toCsgQ.Answers (d.wellFormed hs h2) (Objective.limitReach b) (Answer.region y) :=
  .limitReach (Qual.LF_eq_coe_of_iter (d.toCsgQ.toCSG (d.wellFormed hs h2)) (d.supportOf hs)
    (d.support_toCSG hs h2 hnz) k b y m hlw hiter hfix hy)

end ModelData

end Comp
