/-
Copyright (c) 2026 Gabriel Santos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Santos
-/
import Csg.ReachOp
import Csg.FixedPoints

/-!
# A reusable reachability-value certificate

**Status: confirmed by a clean `lake build`.** The assembly step of
`RockPaperScissorsLfp.lean`'s headline theorem -- `le_antisymm` applied to Knaster-Tarski's two
pinning lemmas, `OrderHom.lfp_le_fixed`/`OrderHom.le_lfp` -- as a combinator any
`CSG`/goal/candidate can call directly.

What this combinator automates is exactly the assembly, and nothing more: given a candidate `v`
that the caller has *already* shown to be an exact fixed point of `reachOp`, and to lower-bound
every pre-fixed point, it hands back the fact that `v` is the least fixed point on the nose. It
does not, and cannot, discharge those two hypotheses itself -- that is the actual mathematical
content of any correctness proof for a specific model, and stays exactly as hard as that model
makes it (a handful of case splits closed by `linarith` for something rock-paper-scissors-sized
and symmetric; realistically an external numeric solver plus a widened interval version of this
same combinator for anything larger).

**The assembly step itself has nothing to do with `CSG`s.** `le_antisymm` applied to
`OrderHom.lfp_le_fixed`/`OrderHom.le_lfp` never touches `reachOp`, `stageValue`, or any `CSG` field
-- it is a fact about an arbitrary monotone self-map `f` of an arbitrary `CompleteLattice`.
`OrderHom.lfp_eq_of_certificate` (`FixedPoints.lean`) states it at that level of generality;
`CSG`'s own `reachOp_lfp_eq_of_certificate` is a one-line wrapper specialising `f` to
`C.reachOp goal hr`. -/

namespace Csg
namespace CSG

variable {S : Type*} {A1 A2 : S → Type*} [Fintype S]
  [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [∀ s, Nonempty (A1 s)] [∀ s, Nonempty (A2 s)]
  [∀ s, DecidableEq (A1 s)] [∀ s, DecidableEq (A2 s)]
variable (C : CSG S A1 A2)

/-- **The payoff.** A candidate `v` that is an exact fixed point of `reachOp`, and that
    lower-bounds every pre-fixed point of `reachOp`, *is* the least fixed point -- the
    Knaster-Tarski pinning argument, generalised from `RockPaperScissorsLfp.lean`'s
    `rpsVStar`-specific proof to an arbitrary `CSG`, goal, and candidate. Callers still have to
    supply `hfixed`/`hlb` themselves: this combinator automates the assembly of the two pinning
    lemmas via `le_antisymm`, not the two mathematical facts underneath it. A one-line wrapper
    around the fully generic `OrderHom.lfp_eq_of_certificate`, specialising its `f` to
    `C.reachOp goal hr`. -/
theorem reachOp_lfp_eq_of_certificate (goal : S → Prop) [DecidablePred goal]
    (hr : ∀ s a1 a2, C.r s a1 a2 = 0) (v : S → Set.Icc (0 : ℝ) 1)
    (hfixed : C.reachOp goal hr v = v)
    (hlb : ∀ b, C.reachOp goal hr b ≤ b → v ≤ b) :
    (C.reachOp goal hr).lfp = v :=
  OrderHom.lfp_eq_of_certificate (C.reachOp goal hr) v hfixed hlb

end CSG
end Csg
