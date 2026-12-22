import Anderson3D.DiffuDel
import Anderson3D.PrefixCommitColour

/-!
# The gap of the converted sites in the late regime

In the late regime, at a stage `s ≥ 1`, an auxiliary site which is not pending during the sweep was coupled at the start of the stage:
the auxiliary sites of the entering state are pending. Its value `a` differs from the report `± reportMag s` by the shift of one
conversion and one update, which is at most half of the report. So `|a| ≥ √w λ / 2 ≥ √w σ / 2`.

* `late_shift_half` : the numbers;
* `gap_of_swInv` : one site under the invariant of the sweep;
* `gap_sweepPre` : the stored records before every tile, for one stage at a buffered entering state;
* `run_gap` : along the finished run at every energy of the band and every site of the torus, before every tile. The energy may be a cut:
  the record of a site is constant on the cells of its own cuts, and every cell has energies which are no cuts of the run.
* `colPre_eq_sweepPre`, `run_gap_col` : the same before every colour.
-/

namespace Anderson3D.PrefixRule

open Set Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapTrans
open Anderson3D.GapALegal Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.Multiscale.MasterRepair3 Anderson3D.FullAssemblyRepaired3 Anderson3D.Buf0 Anderson3D.Stage0Discharge
open Anderson3D.Dens Anderson3D.AugSweep Anderson3D.PrefixCommit Anderson3D.Bdry
open AndersonTools

noncomputable section

section Numbers

variable {P : ScaleParams} {H : HorizonConfig P}

lemma sigma_le_lam (H : HorizonConfig P) : P.σ ≤ H.lam := by
  refine le_of_sq_le_sq ?_ (lam_nonneg' H)
  rw [H.lam_sq]
  unfold Replay.lambdaSq
  have h1 : 0 < P.q ^ H.m := pow_pos P.hq0 _
  have h2 : P.q ^ H.m < 1 := pow_lt_one₀ P.hq0.le P.hq_lt1 H.hm_pos.ne'
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg P.σ]

/-- **In the late regime the shift of a conversion is at most half of `√w λ`, and `√w λ` is at most the report.** -/
lemma late_shift_half (hS : SweepSmall P H) (hCr : 0 ≤ P.C_r) {s : ℕ} (hs : 1 ≤ s) (hl : H.lam > (H.clock s) ^ Freedman.aPar) :
    5 / 2 * ((P.C_r + 1) * H.clock s) + 3 / 2 * Real.sqrt (P.w * H.clock s) ≤ Real.sqrt P.w * H.lam / 2 ∧
      Real.sqrt P.w * H.lam ≤ Replay.reportMag P.σ P.q H.m s := by
  have hl0 := lam_pos' H
  have hw := P.hw_pos
  have hw4 := P.hw_lt_quarter
  have hsm := hS.small
  have hlw := hS.lam_w
  have hl8 : H.lam ≤ 1 / 8 := by nlinarith
  have ht := late_clock_le hl (by linarith)
  have ht0 := H.clock_pos s
  have hrep : Real.sqrt P.w * H.lam ≤ Replay.reportMag P.σ P.q H.m s := by
    unfold Replay.reportMag
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hw.le, H.lam_sq, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    have : P.q ^ s ≤ P.q ^ 1 := pow_le_pow_of_le_one P.hq0.le P.hq_lt1.le hs
    unfold ScaleParams.w; linarith
  refine ⟨?_, hrep⟩
  have hsw : 2 * P.w ≤ Real.sqrt P.w := by
    refine Real.le_sqrt_of_sq_le ?_; nlinarith
  have h1 : Real.sqrt (P.w * H.clock s) ≤ Real.sqrt P.w * H.lam ^ 2 := by
    rw [Real.sqrt_mul hw.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ht.trans (le_of_eq (by ring))⟩
  have h2 : (P.C_r + 1) * H.clock s ≤ 1 / 8 * H.lam ^ 3 := by
    calc (P.C_r + 1) * H.clock s ≤ (P.C_r + 1) * H.lam ^ 4 :=
          mul_le_mul_of_nonneg_left ht (by linarith)
      _ = ((P.C_r + 1) * H.lam) * H.lam ^ 3 := by ring
      _ ≤ 1 / 8 * H.lam ^ 3 := mul_le_mul_of_nonneg_right hsm (by positivity)
  have hsq0 := Real.sqrt_nonneg P.w
  have h3 : H.lam ^ 3 ≤ 1 / 8 * (Real.sqrt P.w * H.lam) := by
    have : H.lam ^ 2 ≤ 1 / 8 * Real.sqrt P.w := by nlinarith
    calc H.lam ^ 3 = H.lam ^ 2 * H.lam := by ring
      _ ≤ 1 / 8 * Real.sqrt P.w * H.lam := mul_le_mul_of_nonneg_right this hl0.le
      _ = _ := by ring
  have h4 : Real.sqrt P.w * H.lam ^ 2 ≤ 1 / 8 * (Real.sqrt P.w * H.lam) := by
    have := mul_le_mul_of_nonneg_left hl8 (mul_nonneg hsq0 hl0.le)
    nlinarith
  have h5 : 0 < Real.sqrt P.w * H.lam := mul_pos (Real.sqrt_pos.2 hw) hl0
  linarith

/-- **One site under the invariant of the sweep**, in the late regime. `e` is the entering record. -/
theorem gap_of_swInv (hS : SweepSmall P H) (hCr : 0 ≤ P.C_r) {s : ℕ} (hs : 1 ≤ s) (hl : H.lam > (H.clock s) ^ Freedman.aPar)
    {e sd : SiteData} {b b' h : Bool} {guard todo : Prop} {m : ℝ} (hI : SwSite P H s e b b' h guard todo sd m)
    (haux : e.kind = .auxiliary → e.pending = true) (hr : e.kind = .coupled → ‖e.rStored‖ ≤ P.C_r + 1)
    (hal : e.kind = .coupled → |e.a| ≤ H.lam) (c : Bool)
    (ha : e.kind = .coupled → e.a = Anderson3D.signVal c * Replay.reportMag P.σ P.q H.m s)
    (hk : sd.kind = .auxiliary) (hp : sd.pending = false) : Real.sqrt P.w * P.σ / 2 ≤ |sd.a| := by
  cases hI with
  | old hk' => rw [hk'] at hk; cases hk
  | fresh hk' ht p hp' =>
    have h1 : e.kind = .auxiliary := hk
    have h2 : p = false := hp
    rw [hp' (haux h1)] at h2; cases h2
  | coup hk' ht p hl' =>
    have h1 : (withP (coupUpd P H s e b (xor b b')) p).kind = e.kind := rfl
    rw [h1, hk'] at hk; cases hk
  | aux hk' ht ξ p hp' =>
    have h2 : p = false := hp
    have hc : e.kind = .coupled := (hp'.resolve_left (by rw [h2]; decide)).2
    obtain ⟨g1, g2⟩ := late_shift_half hS hCr hs hl
    have g3 := converted_report (P := P) (by linarith : 1 ≤ P.C_r + 1) hS.small s e hc (hr hc) (hal hc) ξ
    have g4 : |e.a| = Replay.reportMag P.σ P.q H.m s := by
      have h0 : 0 ≤ Replay.reportMag P.σ P.q H.m s := Real.sqrt_nonneg _
      rw [ha hc, abs_mul, abs_of_nonneg h0]
      cases c <;> simp [Anderson3D.signVal]
    have g5 := abs_sub_abs_le_abs_sub e.a (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a
    rw [abs_sub_comm] at g5
    have g6 := mul_le_mul_of_nonneg_left (sigma_le_lam H) (Real.sqrt_nonneg P.w)
    change _ ≤ |(auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).a|
    linarith
  | term hk' _ h1 => rw [h1] at hk; cases hk

end Numbers

section Gen

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-- **The stored records before every tile of one stage**, at an energy off the cuts, for a buffered entering state. -/
theorem gap_sweepPre (F : SeedFam P_priv I privSite) {A_pass : ℝ} {B0 : ℕ} {C c' D₁ D₂ Kr : ℝ}
    {S0 : Stage0StartData P H} {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ}
    {Qf : FamPred H PrivCoord PrivVal} (hS : SweepSmall P H)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hs : 1 ≤ s.val) (hl : H.lam > (H.clock s.val) ^ Freedman.aPar)
    {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ}
    (hb : bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)) s ω st_in prevCuts)
    {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) (stdRad H Kr ·.val)) ω s st_in prevCuts :
      Set ℝ))
    (h2 : TrialsCommitted (sched F A_pass stageSign s) ω
        (sweepDec ((stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s) P.u P.v ω
          (runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) E) (st_in E))
    (j : ℕ) (hj : j ≤ (sched F A_pass stageSign s).order.length) (i : Torus3D H.L) :
    let r := (sweepPre ((stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s) P.u P.v ω
      (runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) j).2 E i
    r.site.kind = .auxiliary → r.site.pending = false → Real.sqrt P.w * P.σ / 2 ≤ |r.site.a| := by
  intro r hk hp
  have hD := stdRun_ok F A_pass B0 C c' D₁ D₂ S0
  have hn' : E ∉ (prevCuts : Set ℝ) := mem_execCuts_of_prev hn
  have hreg : FamRegular s.val ω st_in prevCuts := hb.1.2
  have hbl := (hb.1.1 E hE hn').1.buf
  have hCr := P.hcr_pos.le.trans P.hcr_le
  have haux := hb.2.aux E hE hn'
  have hsign := hreg.sign_cons E hE hn'
  have hT : SweepTruth (sched F A_pass stageSign s) ω (st_in E) (planSign ω s) (planSign ω (s + 1))
      (fullOmegaTrueSign ω) :=
    sweepTruth_of_entry _ ω hS hbl (fun _ _ => rfl) (seedReads_sched F A_pass stageSign s ω) hsign haux
  have hB := entryBox_of_buffered hS hbl
  have hI := swInv_prefixAccM _ ω _ (st_in E) _ _ _ (hD.valid s) hT h2 j hj i
  have hSt := storedEq_prefix (hD.valid s).order_nodup (hD.sweep s) P.u P.v ω
    (runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) E (st_in E)
    (storedEq_start _ (hb.2.rest.1.1 E hE hn') (runPair_clean ω s.val E)) j hj
  obtain ⟨e1, e2, -, -, e3, -⟩ := eraseExact_eq_iff.mp (hSt.site i)
  have h3 := gap_of_swInv hS hCr hs hl hI (haux i) (hB.stored i) (hB.report i) (planSign ω s i)
    (fun hc => (hsign i hc).trans (stageReportAt_eq_planSign P H ω i (by omega))) (e1.trans hk) (e3.trans hp)
  rwa [e2] at h3

/-- The same from the rows `SoundFor`, `RetryFor`, at all entering families. -/
theorem gap_for (F : SeedFam P_priv I privSite) {A_pass : ℝ} {B0 : ℕ} {C c' D₁ D₂ Kr : ℝ}
    {S0 : Stage0StartData P H} {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ}
    {Qf : FamPred H PrivCoord PrivVal} (hS : SweepSmall P H)
    (h1 : SoundFor (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf))))
    (h2 : RetryFor (stdRun F A_pass B0 C c' D₁ D₂ S0) Kr
      (bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)))) :
    ∀ ω (s : Fin H.m) st_in prevCuts, 1 ≤ s.val → H.lam > (H.clock s.val) ^ Freedman.aPar →
      bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)) s ω st_in prevCuts →
      ∀ E ∈ Ioo P.u P.v, E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) (stdRad H Kr ·.val)) ω s
        st_in prevCuts : Set ℝ) →
      ∀ j ≤ (sched F A_pass stageSign s).order.length, ∀ i,
        let r := (sweepPre ((stdRun F A_pass B0 C c' D₁ D₂ S0).sweep s) P.u P.v ω
          (runPair (stdRun F A_pass B0 C c' D₁ D₂ S0) P.u P.v ω s.val) j).2 E i
        r.site.kind = .auxiliary → r.site.pending = false → Real.sqrt P.w * P.σ / 2 ≤ |r.site.a| :=
  fun ω s st_in prevCuts hs hl hB E hE hn j hj i =>
    gap_sweepPre F hS ω s hs hl hB hE hn
      (committed_rows (K := Kr) (h1 ω s st_in prevCuts hB E hE hn) (h2 ω s st_in prevCuts hB E hE hn)) j hj i

end Gen

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **The gap along the finished run**: before every tile of a late stage, at every energy of the band and every site. -/
theorem run_gap {c : Consts4 ha hab hb} {z : Hz c.k} (h : RowsAt c z) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) (hn1 : 1 ≤ n) (hl : z.H.lam > (z.H.clock n) ^ Freedman.aPar)
    (j : ℕ) (hj : j ≤ (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length) (i : Torus3D z.H.L) :
    let r := (sweepPre ((RL3 z (stdT c.k c.D z)).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z (stdT c.k c.D z)) z.P.u z.P.v ω n) j).2 E i
    r.site.kind = .auxiliary → r.site.pending = false → Real.sqrt z.P.w * z.σ / 2 ≤ |r.site.a| := by
  intro r
  obtain ⟨G, -⟩ := exists_dagRow c z
  have hD : RunLocOK (RL3 z (stdT c.k c.D z)) z.P.u z.P.v := schedRunLocOK _ _ _ _ (c.loc z).ok z.S0
  obtain ⟨e, e1, e2, e3⟩ := exists_sameCell_off hE
    ((sweepPre ((RL3 z (stdT c.k c.D z)).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z (stdT c.k c.D z)) z.P.u z.P.v ω n) j).1 i)
    (runOf h G ω (n + 1) hn).cuts
  have hr : r = (sweepPre ((RL3 z (stdT c.k c.D z)).sweep ⟨n, hn⟩) z.P.u z.P.v ω
      (runPair (RL3 z (stdT c.k c.D z)) z.P.u z.P.v ω n) j).2 e i :=
    (sweepPre_const (hD.sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair_const ω hD n) j hj i e E e3).symm
  rw [hr]
  have W := run_stageView (c.loc z) h.sound h.retry (firstNear_std c z) h.join (c.second z) G ω n hn e1 e2
  exact gap_for (privFam z.I) z.facts.small.sweep h.sound h.retry ω ⟨n, hn⟩ _ _ hn1 hl W.buf e e1 W.off j hj i

end Run

section Colour

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} (D : SweepLoc sch) (u v : ℝ)
  (ω : Ω) {nc : ℕ} (col : Fin sch.nT → Fin nc)

/-- **The state before a colour is a state of the sweep before some tile**, at all sites. -/
theorem colPre_eq_sweepPre (ho : sch.order = colourOrder col) (p : Pr H) (c : ℕ) :
    ∃ j ≤ sch.order.length, colPre D u v ω col p c = sweepPre D u v ω p j := by
  have h1 : sch.order = (((List.finRange nc).take c).flatMap fun a => (List.finRange sch.nT).filter fun k => col k = a) ++
      ((List.finRange nc).drop c).flatMap fun a => (List.finRange sch.nT).filter fun k => col k = a := by
    rw [ho, ← List.flatMap_append, List.take_append_drop]; rfl
  refine ⟨(((List.finRange nc).take c).flatMap fun a => (List.finRange sch.nT).filter fun k => col k = a).length, ?_, ?_⟩
  · conv_rhs => rw [h1]
    rw [List.length_append]; exact Nat.le_add_right _ _
  · unfold sweepPre
    conv_rhs => rw [h1]
    rw [List.take_left]
    unfold colPre
    exact (foldl_colours D u v ω col p _).symm

end Colour

section RunColour

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **The gap before every colour** of a late stage of the finished run. -/
theorem run_gap_col {c : Consts4 ha hab hb} {z : Hz c.k} (h : RowsAt c z) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) (hn1 : 1 ≤ n) (hl : z.H.lam > (z.H.clock n) ^ Freedman.aPar) {nc : ℕ}
    (col : Fin (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).nT → Fin nc)
    (ho : (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order = colourOrder col) (g : ℕ) (i : Torus3D z.H.L) :
    let r := (colPre ((RL3 z (stdT c.k c.D z)).sweep ⟨n, hn⟩) z.P.u z.P.v ω col
      (runPair (RL3 z (stdT c.k c.D z)) z.P.u z.P.v ω n) g).2 E i
    r.site.kind = .auxiliary → r.site.pending = false → Real.sqrt z.P.w * z.σ / 2 ≤ |r.site.a| := by
  obtain ⟨j, hj, e⟩ := colPre_eq_sweepPre ((RL3 z (stdT c.k c.D z)).sweep ⟨n, hn⟩) z.P.u z.P.v ω col ho
    (runPair (RL3 z (stdT c.k c.D z)) z.P.u z.P.v ω n) g
  rw [e]
  exact run_gap h hE ω n hn hn1 hl j hj i

end RunColour

end

end Anderson3D.PrefixRule
