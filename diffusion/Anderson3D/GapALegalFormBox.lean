import Anderson3D.GapALegalFormFib
import Anderson3D.GapALegalFormTrial
import Anderson3D.GapAPreForm

/-!
# Part A, O1: the energy record of one deletion step on the box

Definitions which connect the global energy records with the raw record `rawL` of a tile.

* `boxL`, `boxG`: tile port and share of a global port over `Q_0`.
* `boxF`: function on the tile ports belonging to a global `f`: the average over the global ports, and
  the value of `v` at tile ports without a global port.
* `BoxPull`: the global weights on the box are pulled back from the tile weights.
* `BoxStep`: the record of one deletion step in terms of `recW2`, a variance term with the row sums of
  the tile weights, the surviving edges leaving the box, and the cross error.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Global ports over `Q_0`. -/
def boxQ (A₀ : Finset (Torus3D H.L)) (T : TileConfig P H s l) : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :=
  Finset.univ.filter fun p => portSiteOf p ∈ T.Q_0

variable {A₀ : Finset (Torus3D H.L)}

/-- Tile port of a global port (`a0`: value outside the box, never used). -/
def boxL (T : TileConfig P H s l) (a0 : PortIdx T) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : PortIdx T :=
  if h : portSiteOf p ∈ T.Q_0 then liftPort T p h else a0

/-- Share of a global port in its tile port. -/
def boxG (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ℝ :=
  if portSiteOf p ∈ T.Q_0 then ‖liftGam T e p‖ ^ 2 else 0

open scoped Classical in
/-- Function on the tile ports. -/
def boxF (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (a0 : PortIdx T)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (a : PortIdx T) : ℂ :=
  if fibSum (boxL (A₀ := A₀) T a0) (boxG T e) a = 1 then fibAvg (boxL T a0) (boxG T e) f a
  else v (portSite T a)

/-- Edge weights of the global form. -/
def portWt (A₀ : Finset (Torus3D H.L)) (M : MassState H.L) (p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ℝ :=
  portP A₀ P.w P.q M p * portP A₀ P.w P.q M p' * portF A₀ P.w P.q M p p'

lemma portForm_dirE (M : MassState H.L) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) :
    portForm A₀ P.w P.q M f = dirE (portWt (P := P) A₀ M) f := rfl

/-- Row sum of the tile weights, own site included. -/
def tileRow (T : TileConfig P H s l) (st : TileExecState P H T) (a : PortIdx T) : ℝ :=
  ∑ b, GapAPre.portW T st a b

/-- **What step 1 returns** for one state of the trial (`e`: masses before the tile). -/
structure BoxPull (A₀ : Finset (Torus3D H.L)) (T : TileConfig P H s l) (e : Torus3D H.L → ℝ)
    (a0 : PortIdx T) (st : TileExecState P H T) : Prop where
  pull : ∀ p p', locW (boxQ A₀ T) (portWt (P := P) A₀ (ofExec T st)) p p' =
    pullW (boxL T a0) (boxG T e) (GapAPre.portW T st) p p'
  fib : FibOK (boxL (A₀ := A₀) T a0) (boxG T e) (GapAPre.portW T st)

/-- Weights of the record of a deletion step (`localLIncrement` before the Riesz factors). -/
def stepW (T : TileConfig P H s l) (st pre : TileExecState P H T) (V : Finset (PortIdx T)) :
    PortIdx T → PortIdx T → ℝ :=
  GapAPre.recW2 (fun a => 0 < tilePortMass2 T pre a ∧ a ∉ V) V (GapAPre.portW T st) (GapAPre.portW T pre)

open scoped Classical in
/-- Variance term of a deletion step. -/
def stepVar (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (a0 : PortIdx T)
    (st pre : TileExecState P H T) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) : ℝ :=
  ∑ a, fibVar (boxL T a0) (boxG T e) f a *
    if 0 < tilePortMass2 T pre a then tileRow T pre a - tileRow T st a else 0

open scoped Classical in
/-- Deleted global ports of a step. -/
def stepDel (A₀ : Finset (Torus3D H.L)) (M M' : MassState H.L) : Finset ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) :=
  portAlive A₀ M \ portAlive A₀ M'

open scoped Classical in
/-- Change of the surviving edges with an end outside the box. -/
def stepFar (A₀ : Finset (Torus3D H.L)) (T : TileConfig P H s l) (M M' : MassState H.L)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) : ℝ :=
  dirE (farW (boxQ A₀ T) (stepDel A₀ M M') (portWt (P := P) A₀ M')) f -
    dirE (farW (boxQ A₀ T) (stepDel A₀ M M') (portWt (P := P) A₀ M)) f

open scoped Classical in
/-- **What step 2 returns.** The global record of a deletion step, for every `f`, every `v` and every
constant `c`. -/
def BoxStep (A₀ : Finset (Torus3D H.L)) (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (a0 : PortIdx T)
    (st pre : TileExecState P H T) (V : Finset (PortIdx T)) : Prop :=
  ∀ (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) (c : ℂ), ∃ x : ℝ, 0 ≤ x ∧
    x ≤ crossE (boxQ A₀ T) (stepDel A₀ (ofExec T st) (ofExec T pre)) (portWt (P := P) A₀ (ofExec T st))
      (portAlive A₀ (ofExec T pre)) f c ∧
    portForm A₀ P.w P.q (ofExec T pre) f -
        trForm (portAlive A₀ (ofExec T pre)) (portForm A₀ P.w P.q (ofExec T st)) f =
      GapAPre.gForm (stepW T st pre V) (boxF T e a0 f v) + stepVar T e a0 st pre f +
        stepFar (P := P) A₀ T (ofExec T st) (ofExec T pre) f - x

end

end Anderson3D.GapALegalForm
