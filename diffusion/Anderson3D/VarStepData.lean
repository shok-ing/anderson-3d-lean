import Anderson3D.VarStepHorizon

/-!
# What the stored run reads

`RuleData` lists everything that the stored run of a horizon reads: the band, the step `q`, the disorder `σ`, the four numbers
`Cin, B0, C₅, D`, and the horizon (`m`, `L`, `J_clear`, the factor `κ`). `RuleData.run` is the run written with these data only.
`stored_run_eq` : the stored run of a horizon `z` with the constants `k` **is** `RuleData.run`; so no other constant of `k` (constants
of the estimates, thresholds, `Kr`, `Kc`, `σ_exec`) has any influence on it. Along a `HorSeq` the four numbers are fixed.
-/

namespace Anderson3D.VarStep

open Set Filter Topology
open Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- The parameters which do not change along a sequence of horizons, except the step. -/
structure RunNum (a b : ℝ) where
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  σ : ℝ
  hσ0 : 0 < σ
  hσ_lt : σ < min (stage0SigmaThresh a b) (stage0SigmaThresh a b)
  Cin : ℝ
  B0 : ℕ
  C₅ : ℝ
  D : ℝ

/-- Scale parameters, functions of the band, `q` and `σ`. -/
abbrev RunNum.P (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (p : RunNum a b) : ScaleParams :=
  bandP ha hab hb p.q p.hq_lo p.hq_lt1 4096 (by norm_num) (stage0SigmaThresh a b) p.σ p.hσ0 p.hσ_lt

/-- **The data of the stored run.** -/
structure RuleData (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  p : RunNum a b
  H : HorizonConfig (p.P ha hab hb)
  ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))

namespace RuleData

variable (d : RuleData ha hab hb)

/-- The start. -/
def S0 : Stage0StartData (d.p.P ha hab hb) d.H :=
  bandS0 ha hab hb d.p.q d.p.hq_lo d.p.hq_lt1 4096 (by norm_num) (stage0SigmaThresh a b) d.p.σ d.p.hσ0 d.p.hσ_lt d.H d.ht0

/-- The schedule. -/
def I : SchedInp (d.p.P ha hab hb) d.H where
  hNc := le_of_eq (by norm_num [schedNc] : schedNc = 4096)
  B := Freedman.BPar
  hB := by unfold Freedman.BPar; norm_num
  o := fun _ => 0

/-- Signs and seeds. -/
abbrev Om : Type := FullOmega d.H.L d.H.m (PrivIx d.I) (PrivV d.I)

/-- **The stored run as a function of the data**: cuts and stored records after `j` stages. -/
def run (u v : ℝ) (ω : d.Om) (j : ℕ) : Pr d.H :=
  runPair (schedRunLoc (privFam d.I) (aPass3 d.p.Cin) d.p.B0 d.p.C₅
    (stdStored d.I (d.p.q * crB a b) d.p.D d.p.D) d.S0) u v ω j

end RuleData

/-- The data of a horizon. -/
def dataOf {k : Consts3 ha hab hb} (D : ℝ) (z : Hz k) : RuleData ha hab hb where
  p := ⟨k.q, k.hq_lo, k.hq_lt1, z.σ, z.hσ0, lt_min (z.hσ_lt.trans_le (min_le_right _ _)) (z.hσ_lt.trans_le (min_le_right _ _)),
    k.Cin, k.B0, k.C₅, D⟩
  H := z.H
  ht0 := z.ht0

/-- **The stored run of a horizon is the run of its data.** -/
theorem stored_run_eq {k : Consts3 ha hab hb} (D : ℝ) (z : Hz k) (u v : ℝ) (ω : z.Om) (j : ℕ) :
    runPair (RL3 z (stdT k D z)) u v ω j = (dataOf D z).run u v ω j := rfl

/-- Two horizons with the same data have the same stored run, whatever their other constants are. -/
theorem stored_run_congr {k k' : Consts3 ha hab hb} {D D' : ℝ} {z : Hz k} {z' : Hz k'} (h : dataOf D z = dataOf D' z') (u v : ℝ) (j : ℕ) :
    HEq (fun ω : z.Om => runPair (RL3 z (stdT k D z)) u v ω j) (fun ω : z'.Om => runPair (RL3 z' (stdT k' D' z')) u v ω j) :=
  congr_arg_heq (fun d : RuleData ha hab hb => fun ω : d.Om => d.run u v ω j) h

/-- **Along a sequence of horizons** the numbers `Cin, B0, C₅, D`, `σ` and the factor are the same for all members. -/
theorem HorSeq.data_fixed {X : Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}
    (S : HorSeq X D N β qs σ t₁ kf M) (n : ℕ) :
    let d := dataOf (S.c n).D (S.z n)
    d.p.σ = σ ∧ d.p.Cin = 2 * stage0Csp ∧ d.p.B0 = Freedman.BPar ∧ d.p.C₅ = 1 / 5 ∧ d.p.D = D ∧ d.H.κ = kf :=
  ⟨S.sigma n, (S.unif n).fixed.Cin_eq, (S.unif n).fixed.B0_eq, (S.unif n).fixed.C₅_eq, S.depth n, S.kappa n⟩

end

end Anderson3D.VarStep
