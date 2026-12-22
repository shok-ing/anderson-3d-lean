import Anderson3D.PrefixRuleHeatEnd
import Anderson3D.PrefixRuleSched
import Anderson3D.GapLocClear

/-!
# The clearing step in two charts of one torus

* `rec*_sh`: terminal set, pending component, cut box and anchor of translated records.
* `localCtx_sh`, `ctx_unique`: the local heat context of translated records is the translated context.
* `dec_sh`: equal cuts and translated decisions, from the records and true signs in the ball of the anchor.
* `clearChart_std`: the hypothesis `ClearChart` of a stage for the concrete clearing data.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.HeatExec Anderson3D.ResetGeom
open Anderson3D.GapBIn Anderson3D.GapB Anderson3D.GapLoc Anderson3D.PrefixTree Anderson3D.Multiscale AndersonTools

noncomputable section

section Rec

variable {L : ℕ} [NeZero L] (d : Torus3D L) {R R' : Torus3D L → SiteRec} (hR : ∀ x, R' (x + d) = R x)

lemma pendConn_shift {S S' : Finset (Torus3D L)} (hS : Sh d S S') {n : ℕ} {x y : Torus3D L} (h : pendConn S n x y) :
    pendConn S' n (x + d) (y + d) := by
  induction h with
  | refl => exact pendConn_refl _ _ _
  | tail _ he ih =>
    refine pendConn_trans ih (Relation.ReflTransGen.single ?_)
    unfold pendEdge at he ⊢
    rw [hS, hS, l1_shift]; exact he

omit [NeZero L] in
lemma sh_neg {S S' : Finset (Torus3D L)} (hS : Sh d S S') : Sh (-d) S' S := fun x => by
  rw [← hS (x + -d), neg_add_cancel_right]

lemma pendComp_shift {S S' : Finset (Torus3D L)} (hS : Sh d S S') (n : ℕ) (y : Torus3D L) :
    Sh d (pendComp S n y) (pendComp S' n (y + d)) := by
  classical
  unfold pendComp
  refine hS.filter fun x => ⟨fun h => ?_, pendConn_shift d hS⟩
  have := pendConn_shift (-d) (sh_neg d hS) h
  rwa [add_neg_cancel_right, add_neg_cancel_right] at this

lemma cutBox_shift {T T' B B' : Finset (Torus3D L)} (hT : Sh d T T') (hB : Sh d B B') (n : ℕ) :
    Sh d (clearingCutBox L T B n) (clearingCutBox L T' B' n) := by
  have h1 : Sh d (l1Nbhd L B n) (l1Nbhd L B' n) := by
    unfold l1Nbhd
    exact (sh_univ d).filter fun x => hB.exists_iff fun b => by rw [l1_shift]
  unfold clearingCutBox zeroClassPad
  exact (sh_univ d).filter fun x => h1.exists_iff fun b => by rw [collapsed_shift hT]

include hR

lemma recTerm_sh : Sh d (recTerm R) (recTerm R') := by
  unfold recTerm; exact (sh_univ d).filter fun x => by rw [hR]

lemma recPend_sh : Sh d (recPend R) (recPend R') := by
  unfold recPend; exact (sh_univ d).filter fun x => by rw [hR]

lemma recCore_sh (t : ℝ) (y : Torus3D L) : Sh d (recCore R t y) (recCore R' t (y + d)) :=
  pendComp_shift d (recPend_sh d hR) _ _

lemma recBox_sh (t : ℝ) (y : Torus3D L) : Sh d (recBox R t y) (recBox R' t (y + d)) :=
  cutBox_shift d (recTerm_sh d hR) (recCore_sh d hR t y) _

omit hR in
lemma compAnchor_sh {B : Finset (Torus3D L)} (hB : B.Nonempty) (h : SmallS B) :
    compAnchor (sh d B) = compAnchor B + d := by
  classical
  unfold compAnchor
  rw [anchor_sh d hB h, firstSite_sh d hB h]
  by_cases h1 : unwrappedAnchor B ∈ B
  · rw [ite_eq_left h1, ite_eq_left ((mem_sh d).2 h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h' => h1 ((mem_sh d).1 h')]

end Rec

section Ctx

variable {P : ScaleParams} {H : HorizonConfig P} (d : Torus3D H.L) {s B0 : ℕ} {y : Torus3D H.L}
  {R R' : Torus3D H.L → SiteRec} {c : Torus3D H.L → ℝ} {lo hi : ℝ} {ctx ctx' : HeatExecCtx H.L}

lemma localInp_sh (hR : ∀ x, R' (x + d) = R x) {inp : HeatBoxInput H.L} (h : IsLocalInp P H s B0 y R inp) :
    IsLocalInp P H s B0 (y + d) R' (inpSh d inp) where
  t_eq := h.t_eq
  tf_eq := h.tf_eq
  lam_eq := h.lam_eq
  A_eq := h.A_eq
  B0_eq := h.B0_eq
  B_eq := by
    rw [sh_eq d (recCore_sh d hR _ y), ← h.B_eq]; rfl
  Q_eq := by
    rw [sh_eq d (recBox_sh d hR _ y), ← h.Q_eq]; rfl
  A0_eq := by
    refine (congrArg (sh d) h.A0_eq).trans (sh_eq d ?_).symm
    exact (sh_sh d inp.Q).filter fun x => by rw [hR]
  y0_eq := by
    refine (congrArg (shf d) h.y0_eq).trans (shf_eq d fun x => ?_).symm
    rw [hR]; exact if_congr (mem_sh d) rfl rfl
  b_eq := by
    refine (congrArg (shf d) h.b_eq).trans (shf_eq d fun x => ?_).symm
    rw [hR]; exact if_congr (mem_sh d) rfl rfl
  r_eq := by
    refine (congrArg (shf d) h.r_eq).trans (shf_eq d fun x => ?_).symm
    rw [hR]; exact if_congr (mem_sh d) rfl rfl
  κ_eq := h.κ_eq

/-- The translated context is a local context of the translated records. -/
theorem localCtx_sh (hR : ∀ x, R' (x + d) = R x) (h : IsLocalCtx P H s B0 y R c lo hi ctx) :
    IsLocalCtx P H s B0 (y + d) R' (shf d c) lo hi (ctxSh d ctx) where
  pend := (recPend_sh d hR y).2 h.pend
  small := by rw [(recCore_sh d hR _ y).card]; exact h.small
  inp := localInp_sh d hR h.inp
  consts := h.consts
  lo_eq := h.lo_eq
  hi_eq := h.hi_eq
  core := congrArg (shf d) h.core

lemma inp_unique {inp inp' : HeatBoxInput H.L} (h : IsLocalInp P H s B0 y R inp) (h' : IsLocalInp P H s B0 y R inp') :
    inp = inp' := by
  have hQ : inp.Q = inp'.Q := h.Q_eq.trans h'.Q_eq.symm
  have hA : inp.A0 = inp'.A0 := by rw [h.A0_eq, h'.A0_eq, hQ]
  have hy : inp.y0 = inp'.y0 := by rw [h.y0_eq, h'.y0_eq, hQ]
  have hb : inp.b_ext = inp'.b_ext := by rw [h.b_eq, h'.b_eq, hQ]
  have hr : inp.r_ext = inp'.r_ext := by rw [h.r_eq, h'.r_eq, hQ]
  have h1 := h.t_eq.trans h'.t_eq.symm
  have h2 := h.tf_eq.trans h'.tf_eq.symm
  have h3 := h.lam_eq.trans h'.lam_eq.symm
  have h4 := h.A_eq.trans h'.A_eq.symm
  have h5 := h.B0_eq.trans h'.B0_eq.symm
  have h6 := h.B_eq.trans h'.B_eq.symm
  have h7 := h.κ_eq.trans h'.κ_eq.symm
  clear h h'
  cases inp; cases inp'
  dsimp only at hQ hA hy hb hr h1 h2 h3 h4 h5 h6 h7
  subst hQ hA hy hb hr h1 h2 h3 h4 h5 h6 h7
  rfl

/-- **The local context is unique.** -/
theorem ctx_unique (h : IsLocalCtx P H s B0 y R c lo hi ctx) (h' : IsLocalCtx P H s B0 y R c lo hi ctx') : ctx = ctx' := by
  have h0 := inp_unique h.inp h'.inp
  have h1 := h.consts.1.trans h'.consts.1.symm
  have h2 := h.consts.2.1.trans h'.consts.2.1.symm
  have h3 := h.consts.2.2.1.trans h'.consts.2.2.1.symm
  have h4 := h.lo_eq.trans h'.lo_eq.symm
  have h5 := h.hi_eq.trans h'.hi_eq.symm
  have h6 := h.core.trans h'.core.symm
  have hD : ctx.D = ctx'.D := by
    clear h h'
    generalize ctx.D = D at *
    generalize ctx'.D = D' at *
    cases D; cases D'
    dsimp only at h0 h1 h2 h3 h4 h5 h6
    subst h0 h1 h2 h3 h4 h5 h6
    rfl
  clear h h' h0 h1 h2 h3 h4 h5 h6
  cases ctx; cases ctx'
  dsimp only at hD
  subst hD
  rfl

end Ctx

/-! ## The decision -/

section Dec

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  (d : Torus3D H.L) {B0 : ℕ} {s : Fin H.m} {y : Torus3D H.L} {R R' : Torus3D H.L → SiteRec}

lemma recBall_sh (y : Torus3D H.L) : Sh d (recBall H s y) (recBall H s (y + d)) := by
  unfold recBall; exact (sh_univ d).filter fun x => by rw [l1_shift]

lemma cutRec_sh (hR : ∀ x ∈ recBall H s y, R' (x + d) = R x) (x : Torus3D H.L) :
    cutRec H s (y + d) R' (x + d) = cutRec H s y R x := by
  classical
  unfold cutRec
  by_cases hx : x ∈ recBall H s y
  · rw [ite_eq_left hx, ite_eq_left ((recBall_sh d y x).2 hx), hR x hx]
  · rw [ite_eq_right hx, ite_eq_right fun h => hx ((recBall_sh d y x).1 h)]

/-- The torus is large compared with the balls read. -/
def BigL (H : HorizonConfig P) (s : Fin H.m) : Prop := 6 * H.clock (s.val + 1) ^ (-10 : ℝ) < (H.L : ℝ)

lemma small_ball (hL : BigL H s) : SmallS (recBall H s y) := fun u hu v hv => by
  have h1 := (Finset.mem_filter.1 hu).2
  have h2 := (Finset.mem_filter.1 hv).2
  have h3 : (torusL1Dist H.L u v : ℝ) ≤ torusL1Dist H.L y u + torusL1Dist H.L y v := by
    rw [torusL1Dist_comm H.L y u]; exact_mod_cast torusL1Dist_triangle H.L u y v
  unfold BigL at hL
  have : (3 * torusL1Dist H.L u v : ℝ) < H.L := by linarith
  exact_mod_cast this

lemma small_core (hL : BigL H s) (t : ℝ) : SmallS (recCore (cutRec H s y R) t y) := fun u hu v hv =>
  small_ball hL u (recCore_cutRec_sub t hu) v (recCore_cutRec_sub t hv)

lemma decOK_sh (hL : BigL H s) (hR : ∀ x ∈ recBall H s y, R' (x + d) = R x) {lo hi : ℝ}
    (h : DecOK P H B0 s y (cutRec H s y R) lo hi) : DecOK P H B0 s (y + d) (cutRec H s (y + d) R') lo hi := by
  have hC := cutRec_sh d hR
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨ctx, hctx⟩ := h4 (fun _ => 0) fun _ => by rw [abs_zero]; exact P.hσ0.le
  have hy : y ∈ recCore (cutRec H s y R) (H.clock (s.val + 1)) y := mem_pendComp_self hctx.pend
  refine ⟨h1, ?_, fun x hx => ?_, fun c hc => ?_⟩
  · rw [sh_eq d (recCore_sh d hC _ y), compAnchor_sh d ⟨y, hy⟩ (small_core hL _), ← h2]
  · obtain ⟨x, rfl⟩ := exists_shift d x
    exact (recBall_sh d y x).2 (h3 ((recBox_sh d hC _ y x).1 hx))
  · obtain ⟨c, rfl⟩ := exists_shf d c
    obtain ⟨ctx, hctx⟩ := h4 c fun b => by have := hc (b + d); rwa [shf_add] at this
    exact ⟨_, localCtx_sh d hC hctx⟩

variable {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}

/-- **Cuts and decisions of a translated anchor.** -/
theorem dec_sh (hL : BigL H s) (hR : ∀ x ∈ recBall H s y, R' (x + d) = R x)
    (hη : ∀ x ∈ recBall H s y, fullOmegaTrueSign ω' (x + d) = fullOmegaTrueSign ω x) (C : ℝ) (K : Set ℝ) :
    decCuts P H B0 s (y + d) ω' R' K = decCuts P H B0 s y ω R K ∧ ∀ e,
      (decAt P H B0 C s (y + d) ω' R' K e).V = sh d (decAt P H B0 C s y ω R K e).V ∧
        (decAt P H B0 C s (y + d) ω' R' K e).F = sh d (decAt P H B0 C s y ω R K e).F := by
  have hC := cutRec_sh d hR
  rcases decCtxs_cases P H B0 s y ω R K with ⟨hno, h1⟩ | ⟨hok, ctx, h1, hctx⟩
  · have hno' : ¬ DecOK P H B0 s (y + d) (cutRec H s (y + d) R') (kLo P K) (kHi P K) := fun h => hno (by
      have h2 : ∀ x ∈ recBall H s (y + d), R (x + -d) = R' x := fun x hx => by
        obtain ⟨x, rfl⟩ := exists_shift d x
        rw [add_neg_cancel_right]; exact (hR x ((recBall_sh d y x).1 hx)).symm
      have h3 := decOK_sh (-d) hL h2 h
      rwa [add_neg_cancel_right] at h3)
    rcases decCtxs_cases P H B0 s (y + d) ω' R' K with ⟨_, h1'⟩ | ⟨hok', _⟩
    · refine ⟨by rw [decCuts_empty h1, decCuts_empty h1'], fun e => ?_⟩
      rw [decAt_empty h1, decAt_empty h1']; exact ⟨rfl, rfl⟩
    · exact absurd hok' hno'
  · rcases decCtxs_cases P H B0 s (y + d) ω' R' K with ⟨hno', _⟩ | ⟨_, ctx', h1', hctx'⟩
    · exact absurd (decOK_sh d hL hR hok) hno'
    have hcv : coreVals s.val (y + d) (cutRec H s (y + d) R') ω' = shf d (coreVals s.val y (cutRec H s y R) ω) := by
      classical
      refine shf_eq d fun x => ?_
      unfold coreVals
      by_cases hx : x ∈ recCore (cutRec H s y R) (H.clock (s.val + 1)) y
      · rw [ite_eq_left hx, ite_eq_left ((recCore_sh d hC _ y x).2 hx), hη x (recCore_cutRec_sub _ hx)]
      · rw [ite_eq_right hx, ite_eq_right fun h => hx ((recCore_sh d hC _ y x).1 h)]
    rw [hcv] at hctx'
    obtain rfl := ctx_unique (localCtx_sh d hC hctx) hctx'
    have hB : SmallS ctx.D.inp.B := by rw [hctx.inp.B_eq]; exact small_core hL _
    have hω : ∀ x, reps (ctxSh d ctx) ω' (eX d ctx x) = reps ctx ω x := fun x =>
      hη x.1 (hok.2.2.1 (hctx.inp.Q_eq ▸ ctx.D.inp.hA0_sub_Q
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1))
    refine ⟨by rw [decCuts_eq h1, decCuts_eq h1', heatCuts_sh d hB hω], fun e => ?_⟩
    rw [decAt_eq h1, decAt_eq h1']
    exact ctxDec_sh d hB hω C e

/-! ## Two charts -/

/-- Radius of the balls read. -/
def clearRad (H : HorizonConfig P) (s : Fin H.m) : ℕ := Nat.floor (H.clock (s.val + 1) ^ (-10 : ℝ))

lemma mem_recBall_iff {x : Torus3D H.L} : x ∈ recBall H s y ↔ torusL1Dist H.L y x ≤ clearRad H s := by
  unfold recBall clearRad
  rw [Finset.mem_filter, Nat.le_floor_iff (Real.rpow_nonneg (H.clock_pos _).le _)]
  exact and_iff_right (Finset.mem_univ _)

/-- **Clearing in two charts of one torus.** -/
theorem clearChart_std (hL : BigL H s) (o : Torus3D H.L) (t t' z₀ : Fin 3 → ℤ) (N : ℕ) (C : ℝ)
    (hη : ∀ z, dZ z₀ z ≤ N → fullOmegaTrueSign ω (coordChart o t z) = fullOmegaTrueSign ω' (coordChart o t' z)) :
    ClearChart (clearLoc P H PrivCoord PrivVal B0 C s) (clearLoc P H PrivCoord PrivVal B0 C s) ω ω'
      (coordChart o t) (coordChart o t') dZ z₀ N (2 * clearRad H s) := by
  set δ := dv H.L t t' with hδ
  have hch : ∀ z, coordChart o t' z = coordChart o t z + δ := chart_dv o t t'
  refine ⟨rfl, fun r hr => ⟨fun c c' => c' = c + δ ∧ ∃ z, dZ z₀ z ≤ r ∧ coordChart o t z ∈ recBall H s c, ?_, ?_⟩⟩
  · intro z hz
    refine ⟨⟨fun c hc => ?_, fun c' hc => ?_⟩, hη z (by omega)⟩
    · have hc := (Finset.mem_filter.1 hc).2
      refine ⟨c + δ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl, z, hz, hc⟩
      rw [hch]; exact (recBall_sh δ c _).2 hc
    · have hc := (Finset.mem_filter.1 hc).2
      obtain ⟨c, rfl⟩ := exists_shift δ c'
      rw [hch] at hc
      have hc := (recBall_sh δ c _).1 hc
      exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl, z, hz, hc⟩
  · rintro c _ ⟨rfl, z, hz, hzc⟩
    have hin : ∀ y ∈ recBall H s c, ∃ v, dZ z₀ v ≤ r + 2 * clearRad H s ∧ y = coordChart o t v := fun y hy => by
      have h1 := mem_recBall_iff.1 hzc
      have h2 := mem_recBall_iff.1 hy
      have h3 := torusL1Dist_triangle H.L (coordChart o t z) c y
      rw [torusL1Dist_comm H.L _ c] at h3
      obtain ⟨v, hv, rfl⟩ := (linf_chart_iff o t z (2 * clearRad H s) y).mp
        ((SweepReset.torusLinfDist_le_torusL1Dist _ y).trans (by omega))
      exact ⟨v, dZ_triangle hz hv, rfl⟩
    refine ⟨⟨fun y hy => ?_, fun y' hy => ?_⟩, fun q q' hq => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := hin y hy
      exact ⟨coordChart o t' v, by rw [hch]; exact (recBall_sh δ c _).2 hy, v, hv, rfl, rfl⟩
    · obtain ⟨y, rfl⟩ := exists_shift δ y'
      have hy := (recBall_sh δ c y).1 hy
      obtain ⟨v, hv, rfl⟩ := hin y hy
      exact ⟨_, hy, v, hv, rfl, (hch v).symm⟩
    · have key := fun K => dec_sh (B0 := B0) (ω := ω) (ω' := ω') δ hL (y := c) (R := fun x => toSiteRec (q x))
        (R' := fun x => toSiteRec (q' x)) (fun x hx => by
          obtain ⟨v, hv, rfl⟩ := hin x hx
          exact congrArg toSiteRec (hq _ _ ⟨v, hv, rfl, (hch v).symm⟩).symm) (fun x hx => by
          obtain ⟨v, hv, rfl⟩ := hin x hx
          rw [← hch]; exact (hη v (hv.trans hr)).symm) C K
      refine ⟨funext fun K => (key K).1.symm, fun K E v _ => ?_⟩
      have h1 := ((key K).2 E).1
      have h2 := ((key K).2 E).2
      constructor
      · change _ ↔ coordChart o t' v ∈ (decAt P H B0 C s (c + δ) ω' (fun x => toSiteRec (q' x)) K E).V
        rw [h1, hch]; exact (mem_sh δ).symm
      · change _ ↔ coordChart o t' v ∈ (decAt P H B0 C s (c + δ) ω' (fun x => toSiteRec (q' x)) K E).F
        rw [h2, hch]; exact (mem_sh δ).symm

end Dec

end

end Anderson3D.PrefixRule
