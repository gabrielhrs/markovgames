/-
Copyright (c) 2026 Gabriel Santos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Santos
-/
import Comp.FixLoop

/-!
# The qualitative operators, over a support function

**Status: confirmed by a clean `lake build`.**

Every qualitative operator in `Csg/` -- `Pre1`, `A`, `B`, `LW`, `Apre1`, `Lpre1`, and the fixed
points `G`, `AF` and `LF` above them -- consults the kernel through one thing only: the support of
`K s a1 a2`. None of them reads a probability. So each can be written once, as a computable
function of

    supp : ∀ s, A1 s → A2 s → Finset S

with no game in sight, and that is what this file does. It imports no `Csg` file and proves nothing
about one; it is the algorithm.

**What supplies `supp`** is up to the caller: a filter over a rational kernel row, the keys of a
sparse distribution, a table written out for one game. The operators neither know nor care, and two
callers with equal support functions run the same code on the same data.

**What says the result means anything** is `Comp/QualBridge.lean`: whenever `supp s a1 a2` is the
support of `C.K s a1 a2`, each operator here is the corresponding operator of `C` under
`Finset.coe`, and each loop returns the corresponding fixed point.

**The loops.** `gRegion`, `afRegion` and `lfRegion` run `Comp/FixLoop.lean`'s apply-compare-stop
loop, one, two and three levels deep. `mid` is the limit-sure middle step with the innermost climb
given as an iteration count rather than run to termination, for callers who certify that count
themselves.

**Instance arguments.** Each definition takes the `Fintype` and `DecidableEq` instances its own
body uses and no others, so the sections below differ in what they assume.
-/

namespace Comp

namespace Qual

variable {S : Type*} {A1 A2 : S → Type*}

/-! ## `Pre1`, and sure safety -/

section Pre1

variable [Fintype S] [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [DecidableEq S]

/-- The states from which some row action keeps every column response inside `x`. -/
def pre1 (supp : ∀ s, A1 s → A2 s → Finset S) (x : Finset S) : Finset S :=
  Finset.univ.filter fun s => ∃ a1, ∀ a2, supp s a1 a2 ⊆ x

@[simp]
theorem mem_pre1 (supp : ∀ s, A1 s → A2 s → Finset S) (x : Finset S) (s : S) :
    s ∈ pre1 supp x ↔ ∃ a1, ∀ a2, supp s a1 a2 ⊆ x := by
  simp only [pre1, Finset.mem_filter, Finset.mem_univ, true_and]

/-- One turn of the sure-safety descent: `Pre1(x) ∩ safe`. -/
def gStep (supp : ∀ s, A1 s → A2 s → Finset S) (safe x : Finset S) : Finset S :=
  pre1 supp x ∩ safe

/-- The sure-safety region: the descent from `Finset.univ`, run until it stops. -/
def gRegion (supp : ∀ s, A1 s → A2 s → Finset S) (safe : Finset S) : Finset S :=
  fixFrom (gStep supp safe) Finset.univ

end Pre1

/-! ## `A` and `B` -/

section A

variable [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [DecidableEq S] [∀ s, DecidableEq (A2 s)]

/-- The row actions at `s` that keep every column response outside `v2` inside `y`. -/
def aSet (supp : ∀ s, A1 s → A2 s → Finset S) (s : S) (v2 : Finset (A2 s)) (y : Finset S) :
    Finset (A1 s) :=
  Finset.univ.filter fun a1 => ∀ a2, a2 ∈ v2 ∨ supp s a1 a2 ⊆ y

@[simp]
theorem mem_aSet (supp : ∀ s, A1 s → A2 s → Finset S) (s : S) (v2 : Finset (A2 s)) (y : Finset S)
    (a1 : A1 s) : a1 ∈ aSet supp s v2 y ↔ ∀ a2, a2 ∈ v2 ∨ supp s a1 a2 ⊆ y := by
  simp only [aSet, Finset.mem_filter, Finset.mem_univ, true_and]

end A

section B

variable [∀ s, Fintype (A2 s)] [DecidableEq S]

/-- The column actions at `s` against which some row action in `v1` can reach `x`. -/
def bSet (supp : ∀ s, A1 s → A2 s → Finset S) (s : S) (v1 : Finset (A1 s)) (x : Finset S) :
    Finset (A2 s) :=
  Finset.univ.filter fun a2 => ∃ a1 ∈ v1, (supp s a1 a2 ∩ x).Nonempty

@[simp]
theorem mem_bSet (supp : ∀ s, A1 s → A2 s → Finset S) (s : S) (v1 : Finset (A1 s)) (x : Finset S)
    (a2 : A2 s) : a2 ∈ bSet supp s v1 x ↔ ∃ a1 ∈ v1, (supp s a1 a2 ∩ x).Nonempty := by
  simp only [bSet, Finset.mem_filter, Finset.mem_univ, true_and]

end B

/-! ## `Apre1`, and almost-sure reachability -/

section Apre1

variable [Fintype S] [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [DecidableEq S]
  [∀ s, DecidableEq (A2 s)]

/-- One turn of the innermost `μW` climb: `w ↦ A (B w x s) y s`. -/
def lStep (supp : ∀ s, A1 s → A2 s → Finset S) (x y : Finset S) (s : S) (w : Finset (A1 s)) :
    Finset (A1 s) :=
  aSet supp s (bSet supp s w x) y

/-- The states at which every column action can be driven into `x` by a row action safe for
    `y`. The row-action pool is read off `A ∅ y s`, with no fixed point. -/
def apre1 (supp : ∀ s, A1 s → A2 s → Finset S) (x y : Finset S) : Finset S :=
  Finset.univ.filter fun s => bSet supp s (aSet supp s ∅ y) x = Finset.univ

@[simp]
theorem mem_apre1 (supp : ∀ s, A1 s → A2 s → Finset S) (x y : Finset S) (s : S) :
    s ∈ apre1 supp x y ↔ bSet supp s (aSet supp s ∅ y) x = Finset.univ := by
  simp only [apre1, Finset.mem_filter, Finset.mem_univ, true_and]

/-- One turn of the almost-sure middle chain: `Apre1(x, y) ∪ b`. -/
def afStep (supp : ∀ s, A1 s → A2 s → Finset S) (b y x : Finset S) : Finset S :=
  apre1 supp x y ∪ b

/-- The middle `μX` fixed point at `y`: the climb from `∅`, run until it stops. -/
def afInner (supp : ∀ s, A1 s → A2 s → Finset S) (b y : Finset S) : Finset S :=
  fixFrom (afStep supp b y) ∅

/-- The almost-sure reachability region: the outer `νY` descent from `Finset.univ`, each step of
    which runs the middle loop. -/
def afRegion (supp : ∀ s, A1 s → A2 s → Finset S) (b : Finset S) : Finset S :=
  fixFrom (afInner supp b) Finset.univ

end Apre1

/-! ## `Lpre1`, and limit-sure reachability -/

section Lpre1

variable [Fintype S] [∀ s, Fintype (A2 s)] [DecidableEq S] [∀ s, DecidableEq (A2 s)]

/-- `Lpre1`, given a family `w` of row-action witness sets, one per state: the states at which
    every column action can be driven into `x` by a row action in `w s`. The second region `y` does
    not appear, because it enters only through `w`. -/
def lpre1 (supp : ∀ s, A1 s → A2 s → Finset S) (w : ∀ s, Finset (A1 s)) (x : Finset S) : Finset S :=
  Finset.univ.filter fun s => bSet supp s (w s) x = Finset.univ

@[simp]
theorem mem_lpre1 (supp : ∀ s, A1 s → A2 s → Finset S) (w : ∀ s, Finset (A1 s)) (x : Finset S)
    (s : S) :
    s ∈ lpre1 supp w x ↔ bSet supp s (w s) x = Finset.univ := by
  simp only [lpre1, Finset.mem_filter, Finset.mem_univ, true_and]

end Lpre1

section Loops

variable [Fintype S] [∀ s, Fintype (A1 s)] [∀ s, Fintype (A2 s)] [DecidableEq S]
  [∀ s, DecidableEq (A1 s)] [∀ s, DecidableEq (A2 s)]

/-- The innermost `μW` fixed point at `(x, y, s)`: the climb from `∅`, run until it stops. -/
def lw (supp : ∀ s, A1 s → A2 s → Finset S) (x y : Finset S) (s : S) : Finset (A1 s) :=
  fixFrom (lStep supp x y s) ∅

/-- One turn of the limit-sure middle chain, with the witness family taken to be `k` steps of the
    innermost climb. For a caller that certifies `k` suffices; `lmid` needs no such count. -/
def mid (supp : ∀ s, A1 s → A2 s → Finset S) (k : ℕ) (b y x : Finset S) : Finset S :=
  lpre1 supp (fun s => (lStep supp x y s)^[k] ∅) x ∪ b

/-- One turn of the limit-sure middle chain: `Lpre1(x, y) ∪ b`, with the witness family
    computed by the innermost loop. -/
def lmid (supp : ∀ s, A1 s → A2 s → Finset S) (b y x : Finset S) : Finset S :=
  lpre1 supp (lw supp x y) x ∪ b

/-- The middle `μX` fixed point at `y`. -/
def lfInner (supp : ∀ s, A1 s → A2 s → Finset S) (b y : Finset S) : Finset S :=
  fixFrom (lmid supp b y) ∅

/-- The limit-sure reachability region, which is the value-1 set: the outer `νY` descent from
    `Finset.univ`, over the middle `μX` climb, over the innermost `μW` climb at every state. -/
def lfRegion (supp : ∀ s, A1 s → A2 s → Finset S) (b : Finset S) : Finset S :=
  fixFrom (lfInner supp b) Finset.univ

end Loops

end Qual

end Comp
