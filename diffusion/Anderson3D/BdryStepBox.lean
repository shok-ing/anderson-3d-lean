import Anderson3D.BdryPair

/-!
# Step approximants of Green entries, part 1: one stage boundary, two energies

* `recSt` : the stage state made of given site records; `recCuts` : the level cuts of the stored box inverse. They read the records in the box only.
* `legal_box` : at a legal stage boundary the entry of the full inverse is the entry of the stored inverse on the trimmed ball of radius `2 t^-4` around the first site, up to `t^10`. The second site may be anywhere.
* `legal_two` : for two energies with the same records in the ball, in one cell of `recCuts`, the entries differ by at most `2 t^10` and the resolution of the cuts.
* `ballF_card`, `recCuts_card` : sizes.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open Anderson3D.GapLoc Anderson3D.HeatExec
open AndersonTools

noncomputable section

section Geom

variable {L : ℕ} [NeZero L]

/-- Ball of radius `ρ` around `i`. -/
def ballF (i : Torus3D L) (ρ : ℝ) : Finset (Torus3D L) := Finset.univ.filter fun v => dR i v < ρ

lemma mem_ballF {i v : Torus3D L} {ρ : ℝ} : v ∈ ballF i ρ ↔ dR i v < ρ := by simp [ballF]

/-- Volume of the ball used at the clock `t`. -/
lemma ballF_card (i : Torus3D L) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ((ballF i (2 * t ^ (-4 : ℝ))).card : ℝ) ≤ 79101 / t ^ 16 := by
  have hν : 0 < t ^ 4 := by positivity
  have e4 : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [Real.rpow_neg ht.le]; congr 1; exact_mod_cast Real.rpow_natCast t 4
  have h1 := (expSum_le_Zsum hν (ballF i (2 * t ^ (-4 : ℝ))) i).trans
    ((le_add_of_nonneg_left zero_le_one).trans (one_add_Zsum_le hν (pow_le_one₀ ht.le ht1)))
  have h2 : ((ballF i (2 * t ^ (-4 : ℝ))).card : ℝ) * Real.exp (-2) ≤ expSum (t ^ 4) (ballF i (2 * t ^ (-4 : ℝ))) i := by
    unfold expSum
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => Real.exp_le_exp.2 (neg_le_neg ?_)
    have h3 := mul_le_mul_of_nonneg_left (mem_ballF.1 hv).le hν.le
    rw [e4] at h3
    calc t ^ 4 * dR i v ≤ t ^ 4 * (2 * (t ^ 4)⁻¹) := h3
      _ = 2 := by field_simp
  have h4 : Real.exp 2 ≤ 9 := by
    have h5 := Real.exp_one_lt_d9.le
    calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h5 2
      _ ≤ 9 := by norm_num
  have h6 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  calc ((ballF i (2 * t ^ (-4 : ℝ))).card : ℝ)
      = ((ballF i (2 * t ^ (-4 : ℝ))).card : ℝ) * Real.exp (-2) * Real.exp 2 := by rw [mul_assoc, h6, mul_one]
    _ ≤ 8789 / (t ^ 4) ^ 4 * 9 := mul_le_mul (h2.trans h1) h4 (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [← pow_mul]; ring

/-- The state with the clock `t` and the site records `rec`. -/
def recSt (t : ℝ) (rec : Torus3D L → SiteData) : GlobalStageState L :=
  { stage := 0, t := t, t0 := t, E := 0, site := rec }

/-- Level cuts of the stored inverse on the trimmed box. -/
def recCuts (kf : Factor) (B : Finset (Torus3D L)) (t : ℝ) (rec : Torus3D L → SiteData) (K : ℕ) (δ : ℝ) : Finset ℝ :=
  boxCuts kf (trimBox B (recSt t rec)) (recSt t rec).activeSet (recSt t rec).storedDiag K δ

lemma recCuts_card (kf : Factor) (B : Finset (Torus3D L)) (t : ℝ) (rec : Torus3D L → SiteData) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (recCuts kf B t rec K δ).card ≤ 4 * 8 * B.card ^ 3 * (2 * K + 1) := by
  refine (GapA.Sched.boxCuts_card_le _ _ _ _ K hδ).trans ?_
  gcongr
  exact GapLoc.trimBox_sub _ _

/-- The state has the stored records `rec` in the box. -/
def SameRec (B : Finset (Torus3D L)) (st : GlobalStageState L) (rec : Torus3D L → SiteData) : Prop :=
  ∀ v ∈ B, (st.site v).kind = (rec v).kind ∧ (st.site v).a = (rec v).a ∧ (st.site v).rStored = (rec v).rStored

variable {B : Finset (Torus3D L)} {st : GlobalStageState L} {rec : Torus3D L → SiteData}

lemma SameRec.trim (h : SameRec B st rec) : trimBox B st = trimBox B (recSt st.t rec) :=
  GapTrans.trimBox_congr fun x hx => by rw [(h x hx).1]; rfl

lemma SameRec.diag (h : SameRec B st rec) {v : Torus3D L} (hv : v ∈ B) :
    st.storedDiag v = (recSt st.t rec).storedDiag v := by
  obtain ⟨h1, h2, h3⟩ := h v hv
  have e : (recSt st.t rec).site v = rec v := rfl
  unfold GlobalStageState.storedDiag
  rw [e, h1, h2, h3]
  rfl

lemma SameRec.act (h : SameRec B st rec) {v : Torus3D L} (hv : v ∈ B) :
    v ∈ st.activeSet ↔ v ∈ (recSt st.t rec).activeSet := by
  have e : (recSt st.t rec).site v = rec v := rfl
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, e, (h v hv).1]

lemma SameRec.cuts (h : SameRec B st rec) (kf : Factor) (K : ℕ) (δ : ℝ) :
    recCuts kf B st.t rec K δ = boxCuts kf (trimBox B st) st.activeSet st.storedDiag K δ := by
  unfold recCuts
  rw [← h.trim]
  exact (GapLoc.boxCuts_congr K δ (fun v hv => h.act (GapLoc.trimBox_sub _ _ hv))
    fun v hv => h.diag (GapLoc.trimBox_sub _ _ hv)).symm

end Geom

section Legal

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st st' : GlobalStageState H.L}

/-- Damping and stored precision at a legal boundary. -/
lemma legal_damp (hleg : LegalStageBoundary P H η st) (hS : GapCRow.RowSmall P st.t) (ht : 0 < st.t) :
    (∀ x ∈ st.activeSet, cDamp P st.t ≤ st.t * (st.site x).rExact.im) ∧
      ∀ x ∈ st.activeSet, cDamp P st.t ≤ -(st.storedDiag x).im := by
  obtain ⟨-, hprec, -⟩ := hS.entry
  have hcr := P.hcr_pos
  refine ⟨fun x hx => mul_le_mul_of_nonneg_left (by linarith [(hleg.r_bounds x hx).1]) ht.le, fun x hx => ?_⟩
  rw [stored_im st hx]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hleg.stored_prec x hx))).1
  rw [Complex.sub_im] at h1
  linarith [(hleg.r_bounds x hx).1]

/-- **The entry of the full inverse against the stored inverse on the box.** -/
theorem legal_box (hleg : LegalStageBoundary P H η st) (hS : GapCRow.RowSmall P st.t) (ht : 0 < st.t)
    (hL : 4 * (Nat.ceil (2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    {i j : Torus3D H.L} (hi : i ∈ st.activeSet) (hj : j ∈ st.activeSet) :
    ‖cutExt (trimBox (ballF i (2 * st.t ^ (-4 : ℝ))) st) st.storedDiag st.E i j - st.fullRes i j‖ ≤ st.t ^ (10 : ℕ) := by
  have hL3 : 3 ≤ H.L := by omega
  obtain ⟨ht4, hprec, h12, hmet4, -⟩ := hS.entry
  obtain ⟨hd1, hs1⟩ := legal_damp hleg hS ht
  have hcr := P.hcr_pos
  have hX := (rpow_four_facts ht ht4).1
  have hb : 0 ≤ P.C_met * st.t ^ (-(103 / 100 : ℝ)) := mul_nonneg P.hCmet_pos.le (Real.rpow_nonneg ht.le _)
  have hc : 0 < cDamp P st.t := by unfold cDamp; positivity
  have hν : 0 < st.t ^ 2 := by positivity
  have hball : ∀ v, dR i v < 2 * st.t ^ (-4 : ℝ) → v ∈ ballF i (2 * st.t ^ (-4 : ℝ)) := fun v hv => mem_ballF.2 hv
  have key := near_compare st (trimBox (ballF i (2 * st.t ^ (-4 : ℝ))) st) st.storedDiag
    (R := 1 / 2 * st.t ^ (-4 : ℝ)) hL hc h12 hν (by nlinarith) hS.rate hS.met
    (show (0 : ℝ) ≤ st.t ^ (5001 : ℕ) by positivity) hd1 (fun x _ hx => hs1 x hx) hleg.collapsed_metric
    (fun x _ hx => phys_eq_stored_term st hx)
    (fun x _ hx => by
      rw [phys_sub_stored st ht.le hx, pow_succ' st.t 5000]
      exact mul_le_mul_of_nonneg_left (hleg.stored_prec x hx) ht.le)
    (fun x hx w hw hadj => trim_no_cut hL3 _ st hx hw hadj)
    (mem_trimBox_of_margin hL3 hleg.collapsed_metric hb fun v hv => hball v (by linarith)) hi
    (fun x _ w hw hadj => by
      obtain ⟨r1, r2⟩ := trim_boundary_far hL3 hleg.collapsed_metric hb hball hw hadj
      constructor <;> linarith) hj
  refine key.trans ?_
  have hE0 : 0 ≤ cutErr (6 / cDamp P st.t) (st.t ^ 2) (st.t ^ (5001 : ℕ)) (1 / 2 * st.t ^ (-4 : ℝ)) :=
    cutErr_nonneg hν (by positivity)
  have hZ := (Zsum_pos (show 0 < st.t ^ 2 / 4 by positivity)).le
  have h1 := hS.err
  unfold tauErr at h1
  calc _ ≤ cutErr (6 / cDamp P st.t) (st.t ^ 2) (st.t ^ (5001 : ℕ)) (1 / 2 * st.t ^ (-4 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2
          (mul_nonneg (by positivity) (dR_nonneg i j)))) hE0
    _ ≤ _ := by nlinarith [mul_nonneg hE0 hZ]

/-- **Two energies with the same records near the first site**, in one cell of the cuts of the box. -/
theorem legal_two {t : ℝ} (hleg : LegalStageBoundary P H η st) (hleg' : LegalStageBoundary P H η st')
    (hS : GapCRow.RowSmall P t) (ht : 0 < t) (e : st.t = t) (e' : st'.t = t)
    (hL : 4 * (Nat.ceil (2 * (P.C_met * t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    {rec : Torus3D H.L → SiteData} {i j : Torus3D H.L}
    (hr : SameRec (ballF i (2 * t ^ (-4 : ℝ))) st rec) (hr' : SameRec (ballF i (2 * t ^ (-4 : ℝ))) st' rec)
    {K : ℕ} {δ : ℝ} (hδ : 0 < δ) (hK : 6 / cDamp P t ≤ (K : ℝ) * δ)
    (hs : Replay.sameCell (recCuts H.κ (ballF i (2 * t ^ (-4 : ℝ))) t rec K δ) st.E st'.E)
    (hE : st.E ∉ recCuts H.κ (ballF i (2 * t ^ (-4 : ℝ))) t rec K δ)
    (hE' : st'.E ∉ recCuts H.κ (ballF i (2 * t ^ (-4 : ℝ))) t rec K δ)
    (hi : i ∈ st.activeSet) (hj : j ∈ st.activeSet) (hi' : i ∈ st'.activeSet) (hj' : j ∈ st'.activeSet) :
    ‖st.fullRes i j - st'.fullRes i j‖ ≤ 2 * t ^ (10 : ℕ) +
      ((ballF i (2 * t ^ (-4 : ℝ))).card : ℝ) ^ 2 * (Real.sqrt 2 * (ballF i (2 * t ^ (-4 : ℝ))).card * δ) := by
  subst e
  set B := ballF i (2 * st.t ^ (-4 : ℝ)) with hB
  obtain ⟨ht4, hprec, h12, hmet4, -⟩ := hS.entry
  have hcr := P.hcr_pos
  have hc : 0 < cDamp P st.t := by unfold cDamp; positivity
  have hν : 0 < st.t ^ 2 := by positivity
  have b1 := legal_box hleg hS ht hL hi hj
  have b2 := legal_box hleg' (by rw [e']; exact hS) (by rw [e']; exact ht) (by rw [e']; exact hL) hi' hj'
  rw [e'] at b2
  rw [← hB] at b1 b2
  have hr1 : SameRec B st' rec := hr'
  have eQ : trimBox B st' = trimBox B st := by rw [hr.trim, hr1.trim, e']
  have eD : cutExt (trimBox B st) st'.storedDiag st'.E = cutExt (trimBox B st) st.storedDiag st'.E :=
    cutExt_congr fun x hx => by
      rw [hr.diag (GapLoc.trimBox_sub _ _ hx), hr1.diag (GapLoc.trimBox_sub _ _ hx), e']
  rw [eQ, eD] at b2
  rw [hr.cuts] at hs hE hE'
  have hreal : ∀ x ∈ trimBox B st, x ∉ st.activeSet → (st.storedDiag x).im = 0 := fun x _ hx => by
    have hk : (st.site x).kind = .terminal := by
      by_contra h; exact hx (by simp [GlobalStageState.activeSet, h])
    simp [GlobalStageState.storedDiag, hk]
  have hBd := fun p : ℝ => box_ext_decay st B st.storedDiag p hL hc h12 hν.le hS.rate hS.met
    hleg.collapsed_metric hreal (fun x _ hx => (legal_damp hleg hS ht).2 x hx)
  have hent : ∀ (p : ℝ), ∀ a ∈ st.activeSet, ∀ l ∈ st.activeSet,
      ‖cutExt (trimBox B st) st.storedDiag p a l‖ ≤ 6 / cDamp P st.t := fun p a ha l hl =>
    ((hBd p).2 a ha l hl).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg hν.le (dR_nonneg a l)))))
  have b3 := box_energy_var (trimBox B st) st.activeSet st.storedDiag st.storedDiag (g := 6 / cDamp P st.t) (v := 0)
    hδ (by positivity) le_rfl hK (fun p => (hBd p).1) (fun p => (hBd p).1) hent hent (fun _ _ _ => rfl)
    (fun _ _ _ => by simp) hs hE hE' hi hj
  have hcard : ((trimBox B st).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card (GapLoc.trimBox_sub _ _)
  have b4 : ((1 + 6 / cDamp P st.t * 0) * ((trimBox B st).card : ℝ)) ^ 2 * (Real.sqrt 2 * (trimBox B st).card * δ) ≤
      (B.card : ℝ) ^ 2 * (Real.sqrt 2 * B.card * δ) := by
    rw [mul_zero, add_zero, one_mul]; gcongr
  have n1 : st.fullRes i j - st'.fullRes i j =
      -(cutExt (trimBox B st) st.storedDiag st.E i j - st.fullRes i j) +
        (cutExt (trimBox B st) st.storedDiag st'.E i j - st'.fullRes i j) +
        (cutExt (trimBox B st) st.storedDiag st.E i j - cutExt (trimBox B st) st.storedDiag st'.E i j) := by ring
  rw [n1]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith [b3.trans b4]

end Legal

end

end Anderson3D.Bdry
