import Anderson3D.GapCCorePrec
import Anderson3D.GapAExec2StoredRun

/-!
# Precision of the stored first reset, part 1

* `sweepEndM_err` : along the sweep of one stage the distance of the stored to the exact active
  variable grows at most by the factor two (a coupled update is a Moebius map with small coefficient,
  a conversion shifts both values by the same amount, an auxiliary update changes neither).
* `mid1Val_eq` : the stored vector of the first reset at `x` is the value of `RL.reset1` for the
  records at the sweep end, at an energy of the same cell.
* `first_of_root` : if the state at the root of the first reset is legal and the start is close enough,
  the stored vector is within `t^5000` of the root.
-/

namespace Anderson3D.GapLoc

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Sched Anderson3D.GapA.Exec Anderson3D.GapCRow Anderson3D.GapCCore
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. The stored error along the sweep -/

/-- A Moebius step with small coefficient at most doubles a distance. -/
lemma moebius_err {d r r' : ℂ} (h : ‖d * r‖ ≤ 1 / 4) (h' : ‖d * r'‖ ≤ 1 / 4) :
    ‖r' / (1 - d * r') - r / (1 - d * r)‖ ≤ 2 * ‖r' - r‖ := by
  have key : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → 3 / 4 ≤ ‖1 - z‖ := fun z hz => by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this; linarith
  have h1 := key _ h
  have h2 := key _ h'
  have n1 : 1 - d * r ≠ 0 := norm_pos_iff.1 (by linarith)
  have n2 : 1 - d * r' ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : r' / (1 - d * r') - r / (1 - d * r) = (r' - r) / ((1 - d * r') * (1 - d * r)) := by
    rw [div_sub_div _ _ n2 n1]; congr 1; ring
  rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have h3 : (1 / 2 : ℝ) ≤ ‖1 - d * r'‖ * ‖1 - d * r‖ := by nlinarith
  nlinarith [norm_nonneg (r' - r)]

/-- A conversion keeps the difference of stored and exact value. -/
lemma preconvert_err {t : ℝ} (ht : t ≠ 0) (sd : SiteData) :
    (preconvertSite t sd).rStored - (preconvertSite t sd).rExact = sd.rStored - sd.rExact := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  unfold preconvertSite
  split_ifs
  · dsimp only
    set R : ℝ := ‖Replay.A_coupled sd.a t sd.rStored‖ ^ 2 *
      (sd.rStored / Replay.A_coupled sd.a t sd.rStored).re
    have h1 : ((sd.a : ℂ) - (t : ℂ) * sd.rStored).re = sd.a - t * sd.rStored.re := by
      simp
    have h2 : (⟨R, sd.rStored.im⟩ : ℂ) = (R : ℂ) + (sd.rStored - (sd.rStored.re : ℂ)) := by
      apply Complex.ext <;> simp
    rw [h1, h2]
    push_cast
    field_simp
    ring
  · rfl

/-- **Stored error of a site during the sweep.** -/
lemma swSite_err {s : ℕ} {e : SiteData} {b b' h : Bool} {guard todo : Prop} {sd : SiteData}
    {m R ε : ℝ} (hS : SwSite P H s e b b' h guard todo sd m) (hk : sd.kind ≠ .terminal)
    (hsm : R * H.lam ≤ 1 / 8) (hrS : e.kind = .coupled → ‖e.rStored‖ ≤ R)
    (hrE : e.kind = .coupled → ‖e.rExact‖ ≤ R) (ha : e.kind = .coupled → |e.a| ≤ H.lam)
    (he : e.kind ≠ .terminal → ‖e.rStored - e.rExact‖ ≤ ε) :
    ‖sd.rStored - sd.rExact‖ ≤ 2 * ε := by
  cases hS with
  | old hk' m => exact absurd hk' hk
  | fresh hk' ht p hp =>
    have h1 := he hk'
    have h2 := norm_nonneg (e.rStored - e.rExact)
    change ‖e.rStored - e.rExact‖ ≤ _
    linarith
  | coup hk' ht p hl =>
    have h1 := he (by rw [hk']; exact fun h => by cases h)
    set a' := Anderson3D.signVal (xor b (xor b b')) * Replay.reportMag P.σ P.q H.m (s + 1) with ha'
    have hsg : ∀ c : Bool, |Anderson3D.signVal c| = 1 := fun c => by
      cases c <;> simp [Anderson3D.signVal]
    have hd : |a' - e.a| ≤ 2 * H.lam := by
      have h2 : |a'| ≤ H.lam := by
        rw [ha', abs_mul, hsg, one_mul, abs_of_nonneg (Replay.reportMag_nonneg _ _ _ _)]
        exact reportMag_le_lam H _
      have h3 := abs_sub a' e.a
      linarith [ha hk']
    have hb : ∀ r : ℂ, ‖r‖ ≤ R → ‖((a' - e.a : ℝ) : ℂ) * r‖ ≤ 1 / 4 := fun r hr => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul hd hr (norm_nonneg r) (by linarith [lam_nonneg' H])
      linarith
    exact (moebius_err (hb _ (hrE hk')) (hb _ (hrS hk'))).trans (by linarith)
  | aux hk' ht ξ p hp =>
    have h1 := he hk'
    have h2 := norm_nonneg (e.rStored - e.rExact)
    change ‖(preconvertSite (H.clock s) e).rStored - (preconvertSite (H.clock s) e).rExact‖ ≤ _
    rw [preconvert_err (H.clock_pos s).ne']
    linarith
  | term hk' sd h1 h3 m => exact absurd h1 hk

/-- **Stored error at the sweep end**: at most twice the error at the entry. -/
theorem sweepEndM_err {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω}
    {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' η : Torus3D H.L → Bool}
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η) (hC : TrialsCommitted sch ω d st0)
    {R ε : ℝ} (hB : EntryBox P H R st0) (hrE : ∀ v, (st0.site v).kind = .coupled → ‖(st0.site v).rExact‖ ≤ R)
    (he : ∀ v, (st0.site v).kind ≠ .terminal → ‖(st0.site v).rStored - (st0.site v).rExact‖ ≤ ε)
    (v : Torus3D H.L) (hk : ((sweepEndM sch ω d st0).site v).kind ≠ .terminal) :
    ‖((sweepEndM sch ω d st0).site v).rStored - ((sweepEndM sch ω d st0).site v).rExact‖ ≤ 2 * ε := by
  have h := swInv_prefixAccM sch ω d st0 τ τ' η hV hT hC _ le_rfl v
  rw [prefixAccM_length] at h
  have hsite : ((sweepEndM sch ω d st0).site v).rStored = ((sweepRunM sch ω d st0).st.site v).rStored ∧
      ((sweepEndM sch ω d st0).site v).rExact = ((sweepRunM sch ω d st0).st.site v).rExact := by
    unfold sweepEndM markPending
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [sweepEndM_site_kind] at hk
  rw [hsite.1, hsite.2]
  exact swSite_err h hk hB.hsmall (hB.stored v) (hrE v) (hB.report v) (he v)

/-! ## 2. The stored vector as a value of `ResetLoc` -/

section Run

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-- Stored records at the end of the sweep of stage `s`, guards promoted. -/
abbrev sweepRec (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ) :
    Torus3D H.L → SRec := fun y => promote ((sweepPre (RL.sweep s) P.u P.v ω
      (runPair RL P.u P.v ω s.val) (sch s).order.length).2 E y)

/-- Input cell of the first reset at `x`. -/
abbrev sweepCell (RL : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ)
    (x : Torus3D H.L) : Set ℝ :=
  cellOf (((RL.reset1 s).Nb x).biUnion (sweepPre (RL.sweep s) P.u P.v ω
    (runPair RL P.u P.v ω s.val) (sch s).order.length).1) E

/-- **The stored vector of the first reset as a value of `ResetLoc`**, off the node cuts. -/
theorem mid1Val_eq {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hc : E ∉ midCutsAll RL ω s) (x : Torus3D H.L) :
    ∃ e ∈ Ioo P.u P.v,
      mid1Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E x =
        (RL.reset1 s).val x (sweepRec RL ω s E) e ∧
      Replay.sameCell ((RL.reset1 s).sub x (sweepRec RL ω s E) (sweepCell RL ω s E x)) E e ∧
      E ∉ (RL.reset1 s).sub x (sweepRec RL ω s E) (sweepCell RL ω s E x) ∧
      e ∉ (RL.reset1 s).sub x (sweepRec RL ω s E) (sweepCell RL ω s E x) := by
  have hC := sweepPre_const (hD.sweep s) P.u P.v ω (runPair_const ω hD s.val) (sch s).order.length le_rfl
  have hL := (hD.reset1 s).reads (FullOmega H.L H.m PrivCoord PrivVal) promote
  have hcx : E ∉ ancCuts ((RL.reset1 s).layer (FullOmega H.L H.m PrivCoord PrivVal) promote) ω
      (sweepPre (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) (sch s).order.length).1
      (sweepPre (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) (sch s).order.length).2 x := fun h =>
    hc (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_singleton_self x, h⟩⟩)
  obtain ⟨h1, h2, h3⟩ := ancRep_spec
    (L := (RL.reset1 s).layer (FullOmega H.L H.m PrivCoord PrivVal) promote) (ω := ω) (c := x) hE hcx
  obtain ⟨h4, h5⟩ := (sameCell_ancCuts hL hC x E _).mp h1
  exact ⟨_, h2, rfl, h5, notMem_sub_of_ancCuts hL hC hcx (sameCell_refl' _ E),
    notMem_sub_of_ancCuts hL hC h3 h4⟩

/-- The state at the sweep end carries the records `sweepRec`. -/
theorem hasRec_sweepEnd {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} (s : Fin H.m) (E : ℝ) {st : GlobalStageState H.L}
    (h : HasRec st ((runPair RL P.u P.v ω s.val).2 E)) :
    HasRec (sweepEndM (sch s) ω (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) st)
      (sweepRec RL ω s E) := by
  have hp := runPair_clean (D := RL) (u := P.u) (v := P.v) ω s.val E
  have h0 : StoredEq (sch s) (SweepAccM.init (sch s).nT st) ((runPair RL P.u P.v ω s.val).2 E) :=
    ⟨h, fun i _ => (hp i).1.symm, fun i =>
      ⟨fun h' => Bool.noConfusion ((hp i).2.symm.trans h'), fun h' => absurd h' (Finset.notMem_empty i)⟩⟩
  exact sweepEndM_stored ω _ st
    (storedEq_prefix (hD.valid s).order_nodup (hD.sweep s) P.u P.v ω _ E st h0 _ le_rfl)

/-! ## 3. Precision at one energy -/

/-- **Precision of the stored first reset at one energy.**  `sw` is the state at the sweep end, `z` the
displacement of the exact reset; the state at the root is legal.  The damping constant `c'` of the stored
reset may be smaller than `P.c_r`. -/
theorem first_of_root {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v) {κ Cr t₁ d c' : ℝ}
    (hc0 : 0 < c') (hc' : c' ≤ P.c_r)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    (hrs : RL.reset1 s = resetLoc H.L H.κ Cr c' (H.clock (s.val + 1)))
    (hP : ResetPrecision c' P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift P.C_met κ Cr t₁)
    (ht₁ : H.clock (s.val + 1) ≤ t₁) (hent : HeatExec.HeatEntryClockOK P (H.clock (s.val + 1)))
    (hd : d ≤ κ / Real.log (2 / H.clock (s.val + 1)))
    {E : ℝ} (hE : E ∈ Ioo P.u P.v) (hc : E ∉ midCutsAll RL ω s) {sw : GlobalStageState H.L}
    (hrec : HasRec sw (sweepRec RL ω s E)) (hswE : sw.E = E) (hswt : sw.t = H.clock (s.val + 1))
    (hTT : IsUnit (termBlockReal sw).det) {η : Torus3D H.L → Bool}
    (z rS : {i // i ∈ sw.activeSet} → ℂ)
    (hleg : LegalStageBoundary P H η
      (updateActiveR sw (fun i => (sw.site i.1).rExact + z i) rS))
    (hstart : ∀ i : {i // i ∈ sw.activeSet},
      ‖(sw.site i.1).rStored - ((sw.site i.1).rExact + z i)‖ ≤ d) (i : {i // i ∈ sw.activeSet}) :
    ‖mid1Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E i.1 - ((sw.site i.1).rExact + z i)‖ ≤
      H.clock (s.val + 1) ^ (5000 : ℕ) := by
  obtain ⟨e, -, hval, hcell, hE1, he1⟩ := mid1Val_eq hD hE hc i.1
  rw [hrs] at hval hcell hE1 he1
  set S := updateActiveR sw (fun i => (sw.site i.1).rExact + z i) rS with hS
  set r := sweepRec RL ω s E with hr
  have hSt : S.t = H.clock (s.val + 1) := hswt
  have hSE : S.E = E := hswE
  have hrE : ∀ j : {i // i ∈ sw.activeSet}, (S.site j.1).rExact = (sw.site j.1).rExact + z j :=
    fun j => dite_eq_left j.2
  have hg : ∀ x, (r x).site.kind = (S.site x).kind ∧ (r x).site.a = (S.site x).a ∧
      (r x).site.ℓ = (S.site x).ℓ ∧ (r x).site.rStored = (sw.site x).rStored := fun x => by
    obtain ⟨g1, g2, g3, g4, -⟩ := eraseExact_eq_iff.mp (hrec x)
    exact ⟨g1.symm, g2.symm, g3.symm, g4.symm⟩
  rw [hval, ← hSt, ← hrE i]
  rw [← hSt] at hcell hE1 he1
  refine hP H.κ H.L (by have := H.hL_ge8; omega) S (recEnv S.t e r) (hSt ▸ H.clock_pos _) (hSt ▸ ht₁)
    (fun j hj => P.hcell_pos.trans_le (hleg.ell_bounds j hj).1) hTT
    { resetCoords_of_legal hleg with
      hcr := hc0
      hr_im := fun j hj => hc'.trans ((resetCoords_of_legal hleg).hr_im j hj) }
    hleg.collapsed_metric ?_ hleg.exact_reset
    ⟨rfl, fun x => (hg x).1, fun x => (hg x).2.1, fun x => (hg x).2.2.1⟩ (fun x hx => ?_) i.1 i.2 ?_ ?_ he1
  · rw [hSt]; exact lattice_size (Nat.succ_le_of_lt s.isLt) hent
  · have hx' : x ∈ sw.activeSet := hx
    have h1 := hstart ⟨x, hx'⟩
    rw [hSt]
    change ‖(r x).site.rStored - (S.site x).rExact‖ ≤ _
    rw [(hg x).2.2.2, hrE ⟨x, hx'⟩]
    exact h1.trans hd
  · rw [hSE]; exact hcell
  · rw [hSE]; exact hE1

end Run

end

end Anderson3D.GapLoc
