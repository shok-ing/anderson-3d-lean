import Anderson3D.AugRunResetRun
import Anderson3D.MomRunMarks
import Anderson3D.GapAPreStruct

/-!
# The moduli of the factors during a late sweep

`finR9` compares the modulus of `A_i` before and after a whole sweep. Here the same bound is proved at every slot of every
first trial: `run_modulus`. In the finished run, at a late stage `n`, before every slot of the first trial of every tile, and for
every site `i` that is active then,

`| ‖A_i(now)‖ - ‖A_i(start of the stage)‖ | ≤ sitC * sqrt (clock n)`.

The seed `ω'` of the trial is arbitrary (no spatial alarm up to that slot); the past is the one of the run. The constant
`sitC` depends on the band constants only. `trial_modulus` is the statement for one trial and one site.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapALegal
  Anderson3D.GapAReset2 Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamAcc)
open AndersonTools

noncomputable section

section One

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

lemma siteAv_q (sd : SiteData) : siteAv (H.clock s) sd P.q = recA (H.clock (s + 1)) sd := by
  unfold siteAv recA; rw [H.clock_succ]

lemma siteAv_one (sd : SiteData) : siteAv (H.clock s) sd 1 = recA (H.clock s) sd := by
  unfold siteAv recA; rw [one_mul]

/-- One site, at the start of a trial or later without a visit in it. -/
lemma modulus_of_swSite {e sd : SiteData} {b b' h : Bool} {g t : Prop} {m : ℝ} (hsw : SwSite P H s e b b' h g t sd m)
    (hn : sd.kind ≠ .terminal) (hl : H.lam > (H.clock s) ^ Freedman.aPar) (hs : 1 ≤ s)
    (he : e.kind = .coupled → e.a = Anderson3D.signVal b * Replay.reportMag P.σ P.q H.m s)
    (hr : ‖e.rExact‖ ≤ P.C_r) (hrS : ‖e.rStored - e.rExact‖ ≤ H.clock s ^ (5000 : ℕ)) (ha : |e.a| ≤ P.M_aux)
    (hsm : 2 * H.lam * P.C_r ≤ 1 / 2) :
    |‖siteAv (H.clock s) sd m‖ - ‖recA (H.clock s) e‖| ≤ sitC P * Real.sqrt (H.clock s) := by
  have hCr := P.hcr_pos.le.trans P.hcr_le
  have hMa : 0 ≤ P.M_aux := (abs_nonneg _).trans ha
  have hC : 0 ≤ sitC P * Real.sqrt (H.clock s) := by unfold sitC; positivity
  have hmag : ∀ j, |Replay.reportMag P.σ P.q H.m j| ≤ H.lam := fun j => by
    refine abs_le_of_sq_le_sq ?_ (lam_nonneg' H)
    have h1 := stage_reportMag_sq H (P := P) j
    have h2 := H.clock_pos j
    have h3 := H.lam_sq
    nlinarith
  have hsg : ∀ b : Bool, |Anderson3D.signVal b| = 1 := fun b => by cases b <;> simp [Anderson3D.signVal]
  by_cases ht : t
  · obtain ⟨p, rfl, -, rfl⟩ := hsw.fresh_of ht hn
    rw [siteAv_one]
    have : recA (H.clock s) (withP e p) = recA (H.clock s) e := rfl
    rw [this, sub_self, abs_zero]
    exact hC
  · have hm := hsw.mass_q ht hn
    rw [hm, siteAv_q]
    refine swSite_A hsw ht hn (fun hc => ?_) he hr hrS ha (fun hc => ?_)
    · cases hsw with
      | old hk => exact absurd hk hn
      | fresh hk ht' p hp => exact absurd ht' ht
      | coup hk ht' p hf => exact hf hl hs
      | aux hk ht' ξ p hp =>
        have h2 : (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).kind = .coupled := hc
        rw [auxUpd_kind hk] at h2; cases h2
      | term hk sd h1 h3 => exact absurd h1 hn
    · cases hsw with
      | old hk => exact absurd hk hn
      | fresh hk ht' p hp => exact absurd ht' ht
      | coup hk ht' p hf =>
        have e1 : (withP (coupUpd P H s e b (xor b b')) p).a =
            Anderson3D.signVal (xor b (xor b b')) * Replay.reportMag P.σ P.q H.m (s + 1) := rfl
        have h1 : |(withP (coupUpd P H s e b (xor b b')) p).a - e.a| ≤ 2 * H.lam := by
          rw [e1, he hk]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, hsg, hsg, one_mul, one_mul]
          linarith [hmag s, hmag (s + 1)]
        exact (mul_le_mul_of_nonneg_right h1 hCr).trans hsm
      | aux hk ht' ξ p hp =>
        have h2 : (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) ξ).kind = .coupled := hc
        rw [auxUpd_kind hk] at h2; cases h2
      | term hk sd h1 h3 => exact absurd h1 hn

/-- **One trial at one site**, before any slot. `e`: record at the start of the stage; `stA`, `mass`: start of the trial. -/
theorem trial_modulus {l : ℕ} (T : TileConfig P H s l) (ω' : TileOmega P H T) (σ₀ : Torus3D H.L → Bool)
    (stA : GlobalStageState H.L) (mass : Torus3D H.L → ℝ) (v : Torus3D H.L) {rem : List (Torus3D H.L)} {e new : SiteData}
    {b b' h : Bool} {guard todo : Prop} {m' : ℝ}
    (hσ : σ₀ v = decide (0 < (stA.site v).a))
    (h_entry : e.kind = .coupled → decide (0 < e.a) = b)
    (hS : SwSite P H s e b b' h guard todo (stA.site v) (mass v))
    (hR : SiteRes T σ₀ ω' rem (preSiteM T stA mass v) (preMass stA mass v) v new m')
    (hslot : v ∈ T.slotList → todo) (hnew : new.kind ≠ .terminal)
    (hl : H.lam > (H.clock s) ^ Freedman.aPar) (hs : 1 ≤ s)
    (he : e.kind = .coupled → e.a = Anderson3D.signVal b * Replay.reportMag P.σ P.q H.m s)
    (hr : ‖e.rExact‖ ≤ P.C_r) (hrS : ‖e.rStored - e.rExact‖ ≤ H.clock s ^ (5000 : ℕ)) (ha : |e.a| ≤ P.M_aux)
    (hsm : 2 * H.lam * P.C_r ≤ 1 / 2) :
    |‖siteAv (H.clock s) new m'‖ - ‖recA (H.clock s) e‖| ≤ sitC P * Real.sqrt (H.clock s) := by
  have hnA : (stA.site v).kind ≠ .terminal := fun h' => hR.pre_nonterm hnew ((preSiteM_terminal T stA mass v).2 h')
  -- a converted site has the modulus of a converted and visited one
  have conv : ∀ {p : Bool}, e.kind ≠ .terminal → ∀ {sd : SiteData} {m : ℝ}, sd.kind = .auxiliary →
      sd.ℓ = (withP (preconvertSite (H.clock s) e) p).ℓ →
      |‖siteAv (H.clock s) sd m‖ - ‖recA (H.clock s) e‖| ≤ sitC P * Real.sqrt (H.clock s) := by
    intro p hk sd m hsd hell
    have h1 := modulus_of_swSite (P := P) (H := H) (s := s) (b := b) (b' := b') (h := h) (g := True) (t := False)
      (SwSite.aux hk not_false false true (Or.inl rfl)) (by
        change (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) false).kind ≠ _
        rw [auxUpd_kind hk]; decide) hl hs he hr hrS ha hsm
    have h2 : siteAv (H.clock s) sd m =
        siteAv (H.clock s) (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) false) true) P.q := by
      have h3 : (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) e) false) true).kind = .auxiliary :=
        auxUpd_kind (P := P) (ξ := false) hk
      unfold siteAv
      rw [ite_eq_right (by rw [hsd]; decide), ite_eq_right (by rw [h3]; decide), hell]
      rfl
    rw [h2]; exact h1
  have pre_eq : v ∈ T.slotList → ∃ p, stA.site v = withP e p ∧ (e.pending = true → p = true) ∧ mass v = 1 :=
    fun hv => hS.fresh_of (hslot hv) hnA
  generalize hpre : preSiteM T stA mass v = pre at hR
  cases hR with
  | keep hk =>
    by_cases hc : v ∈ T.preconvSet stA
    · have hv : v ∈ T.slotList := by
        unfold TileConfig.preconvSet at hc
        split_ifs at hc <;> exact List.mem_toFinset.mp (Finset.mem_inter.mp hc).1
      obtain ⟨p, hcur, -, hm⟩ := pre_eq hv
      have hke : e.kind ≠ .terminal := by rw [hcur] at hnA; exact hnA
      have hpe : new = withP (preconvertSite (H.clock s) e) p := by
        rw [← hpre]; unfold preSiteM
        rw [ite_eq_left hc, hm, one_mul, hcur, preconvertSite_withP]; rfl
      refine conv (p := p) hke ?_ (by rw [hpe])
      have h1 : new.kind ≠ .coupled := by rw [hpe]; exact preconvertSite_ne_coupled _ _
      cases hkk : new.kind with
      | coupled => exact absurd hkk h1
      | auxiliary => rfl
      | terminal => exact absurd hkk hnew
    · have hpe : new = stA.site v := by rw [← hpre]; unfold preSiteM; rw [ite_eq_right hc]
      have hm : preMass stA mass v = mass v := by
        unfold preMass
        rw [ite_eq_left (by simpa [GlobalStageState.activeSet] using hnA)]
      rw [hpe, hm]
      exact modulus_of_swSite hS hnA hl hs he hr hrS ha hsm
  | coup hv hrem hk hrev =>
    obtain ⟨_, hpe⟩ := preSiteM_coupled (hpre ▸ hk)
    rw [hpre] at hpe
    obtain ⟨p, hcur, -, -⟩ := pre_eq hv
    have hke : e.kind = .coupled := by rw [hpe, hcur] at hk; exact hk
    have hsig : σ₀ v = b := by rw [hσ, hcur]; exact h_entry hke
    have hf : omegaNextFlip T ω' v = false := by
      cases hf : omegaNextFlip T ω' v
      · rfl
      · exact absurd ⟨(isLate_iff T).2 hl, hs, hf⟩ hrev
    have h1 := modulus_of_swSite (P := P) (H := H) (s := s) (b := b) (b' := b) (h := h) (g := True) (t := False)
      (SwSite.coup hke not_false p (fun _ _ => rfl)) (by
        change e.kind ≠ _
        rw [hke]; decide) hl hs he hr hrS ha hsm
    rw [Bool.xor_self] at h1
    rw [hpe, hsig, hf, hcur]
    exact h1
  | aux hv hrem hk ξ =>
    obtain ⟨p, hcur, -, hm⟩ := pre_eq hv
    have hke : e.kind ≠ .terminal := by rw [hcur] at hnA; exact hnA
    have hpe : pre = withP (preconvertSite (H.clock s) e) p := by
      rw [← hpre]; unfold preSiteM
      split_ifs with hc
      · rw [hm, one_mul, hcur, preconvertSite_withP]; rfl
      · rw [hcur, preconvertSite_of_ne]
        intro hec
        rw [← hpre] at hk
        unfold preSiteM at hk
        rw [ite_eq_right hc, hcur] at hk
        have : e.kind = .auxiliary := hk
        rw [this] at hec; cases hec
    refine conv (p := p) hke hk ?_
    change pre.ℓ = _
    rw [hpe]
  | term x hx hrev hd hk hpend sd h1 h2 h3 => exact absurd h1 hnew

end One

/-! ## One sweep -/

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {I : Incl P} {π : Par} {X : Type} {V : X → Type}
  {Qx : FamPred H X V} {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m}
  {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {C_ord c_o : ℝ}

/-- **The moduli before every slot of every first trial of a late sweep.** -/
theorem sweep_modulus (hS : SigmaSmall P H π) (hO : SchedOK D ω s)
    (hin : bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ))
    (hCom : TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E))
    (hl : H.lam > (H.clock s) ^ Freedman.aPar) (hs : 1 ≤ s.val) (j : ℕ) (hj : j < (D.sched s).order.length)
    (ω' : TileOmega P H ((D.sched s).cfg (D.sched s).order[j])) (n : ℕ)
    (hn1 : n ≤ ((D.sched s).cfg (D.sched s).order[j]).numSlots) :
    let acc := prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) j
    let st := runTileFreeM ((D.sched s).cfg (D.sched s).order[j]) acc.st acc.mass ((D.sched s).signOf acc.st)
      (D.sched s).A_pass n ω'
    st.spatialAlarm = false → ∀ i ∈ st.curSt.activeSet,
      |‖tileSiteA ((D.sched s).cfg (D.sched s).order[j]) st i‖ - ‖(st_in E).siteA i‖| ≤ sitC P * Real.sqrt (H.clock s) := by
  intro acc st hal i hi
  have hn' := mem_execCuts_of_prev hn
  have hb := (hin.1.1 E hE hn').1.buf
  have hleg := hb.legal
  have hst : (st_in E).t = H.clock s := by rw [hleg.t_eq, hb.stage_eq]
  have hT := sweepTruth_of_entry (D.sched s) ω hS.sweep hb hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  have h := swInv_prefixAccM (D.sched s) ω (D.dec ω s st_in E) (st_in E) _ _ _ hO.valid hT hCom j hj.le i
  have hinv := (runTileFreeM_inv ((D.sched s).cfg (D.sched s).order[j]) acc.st acc.mass ((D.sched s).signOf acc.st)
    (D.sched s).A_pass ω' n hn1 hal).1.site i
  have hkn : (st.curSt.site i).kind ≠ .terminal := (Finset.mem_filter.1 hi).2
  have hia : i ∈ (st_in E).activeSet := by
    have h1 : (acc.st.site i).kind ≠ .terminal := fun h' =>
      hinv.pre_nonterm hkn ((preSiteM_terminal _ acc.st acc.mass i).2 h')
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.e_nonterm h1⟩
  have q2 : (st_in E).siteA i = recA (H.clock s) ((st_in E).site i) := by
    unfold GlobalStageState.siteA recA
    rw [hst]
  rw [q2, tileSiteA_eq_siteAv]
  have hCr : 0 ≤ P.C_r := P.hcr_pos.le.trans P.hcr_le
  have hsm : 2 * H.lam * P.C_r ≤ 1 / 2 := by
    have := hS.sweep.small
    have := lam_nonneg' H
    nlinarith
  refine trial_modulus _ ω' ((D.sched s).signOf acc.st) acc.st acc.mass i (hT.sign_rule _ i) (hT.entry i)
    h hinv (fun hv => (todoAt_slot hO.valid hj (List.mem_toFinset.mpr hv)).1) hkn hl hs (fun hc => ?_)
    (hleg.r_bounds i hia).2.2 (by have := hleg.stored_prec i hia; rwa [hst] at this) (hleg.a_bound i hia) hsm
  have hcons := hleg.coupled_cons i hia hc
  rw [hst] at hcons
  have hb := eq_reportVal_of_cons H hcons
  rw [hT.entry i hc] at hb
  exact hb

end Sweep

/-! ## The finished run -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

/-- **The moduli during the late sweeps of the finished run**, for every sample and every energy off the cuts. -/
theorem run_modulus (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) (hl : Late z n)
    {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ)
    (hj : j < ((Ex3 z T).sched ⟨n, hn⟩).order.length)
    (ω' : TileOmega z.P z.H (((Ex3 z T).sched ⟨n, hn⟩).cfg ((Ex3 z T).sched ⟨n, hn⟩).order[j])) (i₀ : ℕ)
    (hi₀ : i₀ ≤ (((Ex3 z T).sched ⟨n, hn⟩).cfg ((Ex3 z T).sched ⟨n, hn⟩).order[j]).numSlots) :
    let sch := (Ex3 z T).sched ⟨n, hn⟩
    let st0 := (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state
    let acc := prefixAccM sch ω ((Ex3 z T).dec ω ⟨n, hn⟩ st0 E) (st0 E) j
    let st := runTileFreeM (sch.cfg sch.order[j]) acc.st acc.mass (sch.signOf acc.st) sch.A_pass i₀ ω'
    st.spatialAlarm = false → ∀ i ∈ st.curSt.activeSet,
      |‖tileSiteA (sch.cfg sch.order[j]) st i‖ - ‖(st0 E).siteA i‖| ≤ sitC (refP k) * Real.sqrt (z.H.clock n) := by
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have hO : SchedOK (Ex3 z T) ω ⟨n, hn⟩ := schedOK_stored ω _
  have hCom := (stageInS3 L h1 h2 h3 h4 V.buf).committed E hE V.off
  exact sweep_modulus (P := z.P) (H := z.H) z.facts.small hO V.buf hE V.off hCom hl.lt_lam hl.one_le j hj ω' i₀ hi₀

end

end Anderson3D.MomRun
