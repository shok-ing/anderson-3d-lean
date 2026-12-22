import Anderson3D.GapTransCuts
import Anderson3D.GapLocEnt

/-!
# Transfer stored → exact, 20: the entering inverses

`entG_init`: the comparison `EntG` of the exact entering inverse at the energy of the state with the stored
box inverse at the representative energy, from `ent_rows`, `ent_tail`.  Inputs: the metric bound and the
coordinates at entry, both energies in one cell of `trialCuts` and off the cuts, the geometry `EntGeo`, the
numerical conditions `EntNum`.  `ε` is the stored precision, `δ` the precision of the comparison.
-/

namespace Anderson3D.GapTrans

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc
open Anderson3D.GapALegal Anderson3D.OrdinaryTile.GapAPre Anderson3D.GapCRow
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {X δ ε η : ℝ}
  {B : Finset (Torus3D H.L)} {K : RowConst}

lemma boxCuts_congr {L : ℕ} [NeZero L] {kf : Factor} {Q A A' : Finset (Torus3D L)} (h : ∀ x ∈ Q, x ∈ A ↔ x ∈ A')
    (y : Torus3D L → ℂ) (K : ℕ) (δ : ℝ) : boxCuts kf Q A y K δ = boxCuts kf Q A' y K δ := by
  have h1 : (Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A) = Finset.univ.filter fun i : {x // x ∈ Q} => i.1 ∈ A' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h i.1 i.2
  unfold boxCuts
  rw [h1]

lemma trimBox_congr {L : ℕ} [NeZero L] {B : Finset (Torus3D L)} {st st' : GlobalStageState L}
    (h : ∀ x ∈ B, (st.site x).kind = .terminal ↔ (st'.site x).kind = .terminal) : trimBox B st = trimBox B st' := by
  have hT : st.terminalSet ∩ B = st'.terminalSet ∩ B := by
    ext x
    simp only [Finset.mem_inter, GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, b⟩ => ⟨(h x b).1 a, b⟩, fun ⟨a, b⟩ => ⟨(h x b).2 a, b⟩⟩
  unfold trimBox
  simp only [hT]

lemma trimBox_sub {L : ℕ} [NeZero L] (B : Finset (Torus3D L)) (st : GlobalStageState L) : trimBox B st ⊆ B :=
  Finset.filter_subset _ _

lemma trimBox_univ {L : ℕ} [NeZero L] (st : GlobalStageState L) : trimBox Finset.univ st = Finset.univ :=
  Finset.filter_true_of_mem fun _ _ _ _ _ _ => Finset.mem_univ _

/-- With the whole torus as box, the box inverse is the lattice inverse. -/
lemma boxRes_univ {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (m : Torus3D L → ℝ) (i j : Torus3D L) :
    boxRes Finset.univ t st m i j = (mixedOp t st m)⁻¹ i j := by
  have hm : ∀ x : Torus3D L, x ∈ trimBox Finset.univ st := fun x => by rw [trimBox_univ]; exact Finset.mem_univ x
  have h1 := Matrix.inv_submatrix_equiv (mixedOp t st m) (Equiv.subtypeUnivEquiv hm) (Equiv.subtypeUnivEquiv hm)
  unfold boxRes
  rw [dite_eq_left ⟨hm i, hm j⟩]
  exact congrFun (congrFun h1 ⟨i, hm i⟩) ⟨j, hm j⟩

/-- Diagonal of the mixed operator at an active site. -/
lemma mixedDiag_act {L : ℕ} [NeZero L] {t : ℝ} {S : GlobalStageState L} {w : Torus3D L → ℝ} {x : Torus3D L}
    (h : (S.site x).kind ≠ .terminal) :
    mixedDiag t S w x = ((S.site x).a : ℂ) - ((w x * t : ℝ) : ℂ) * (S.site x).rExact := by
  unfold mixedDiag
  split
  · rename_i h'; exact absurd h' h
  · rfl

lemma mixedDiag_term {L : ℕ} [NeZero L] {t : ℝ} {S : GlobalStageState L} {w : Torus3D L → ℝ} {x : Torus3D L}
    (h : (S.site x).kind = .terminal) : mixedDiag t S w x = ((S.site x).a : ℂ) := by
  unfold mixedDiag; rw [h]

/-- Geometry of one trial for the comparison: `B` contains the `r + ρ` neighbourhood of `K_0 ∪ Q_0`. -/
structure EntGeo (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (X ρ r : ℝ) (nB : ℕ) : Prop where
  r0 : 0 < r
  ball : ∀ x, (x ∈ T.K_0 ∨ x ∈ T.Q_0) → ∀ v, dR x v < r + ρ → v ∈ B
  cQ : casR T ⊆ T.Q_test
  cardK : (T.K_0.card : ℝ) ≤ X ^ 41
  cardQ : (T.Q_0.card : ℝ) ≤ X ^ 41
  cardB : B.card ≤ nB

/-- Numerical conditions of the comparison: metric defect `b`, damping `c`, rate `ν`, distances `ρ`, `r`,
stored precision `ε`, cuts of resolution `δc` and range `Kc δc`, at most `nB` sites in the box. -/
structure EntNum (T : TileConfig P H s l) (X δ ε b c ν ρ r δc : ℝ) (Kc nB : ℕ) : Prop where
  c0 : 0 < c
  c12 : c ≤ 12
  b0 : 0 ≤ b
  ν0 : 0 < ν
  ν1 : ν ≤ 1
  νc : ν ≤ c / 48
  νb : 2 * ν * b ≤ 1
  damp : c ≤ P.q * T.t * (P.c_r / 2)
  half : ε ≤ P.c_r / 2
  δ0 : 0 ≤ δ
  dc : 0 < δc
  kc : 6 / c ≤ (Kc : ℝ) * δc
  X2 : 6 / c ≤ X ^ 2
  far : 2 * b + 1 < ρ
  near : ∀ n : ℕ, n ≤ nB → 2 * (cutErr (6 / c) ν ε (ρ - (2 * b + 2)) ^ 2 * Zsum (ν / 2)) +
    2 * ((n : ℝ) * ((n : ℝ) ^ 2 * (Real.sqrt 2 * (n : ℝ) * δc)) ^ 2) ≤ (X ^ 2 * δ) ^ 2
  tail : (6 / c * Real.exp (-(ν / 2 * r))) ^ 2 * Zsum ν ≤ (X ^ 2 * δ) ^ 2

variable {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool}
  {rec : Torus3D H.L → SiteData} {Er b c ν ρ r δc C0 : ℝ} {Kc nB : ℕ}

/-- **Closeness of the entering inverses.** -/
theorem entG_init (hD : EntD T X ε B (initTileExecStateM T st m σ) (locInit T B Er rec m' σ'))
    (hc : EntryCoord T η C0 σ (preSiteM T st m) (preMass st m)) (hη : 0 ≤ η)
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < H.L) (hmet : MetricOK b (initTileExecStateM T st m σ))
    (hg : EntGeo T B X ρ r nB) (hn : EntNum T X δ ε b c ν ρ r δc Kc nB)
    (hs : Replay.sameCell (trialCuts T B rec m' σ' Kc δc) st.E Er)
    (hE : st.E ∉ trialCuts T B rec m' σ' Kc δc) (he : Er ∉ trialCuts T B rec m' σ' Kc δc) :
    ∃ R, EntG T X δ B R (initTileExecStateM T st m σ) (locInit T B Er rec m' σ') := by
  classical
  have hL3 : 3 ≤ H.L := by omega
  have hq := P.hq0
  have ht := T.t_pos
  have hcr := P.hcr_pos
  have hρ : 0 < ρ := by have := hn.far; have := hn.b0; linarith
  have h6 : 0 < 6 / c := div_pos (by norm_num) hn.c0
  set e : TileExecState P H T := initTileExecStateM T st m σ with he_def
  set h : TileExecState P H T := locInit T B Er rec m' σ' with hh_def
  set M := msOf e with hM
  set y := trialDiag T B rec m' σ' with hy
  set d := mixedDiag T.t e.curSt e.portMass with hd
  have hy' : y = mixedDiag T.t h.curSt h.portMass := rfl
  -- coordinates at the active sites
  have hco : ∀ i ∈ e.curSt.activeSet, P.q ≤ e.portMass i ∧ P.c_r ≤ (e.curSt.site i).rExact.im := fun i hi => by
    have hk : (preSiteM T st m i).kind ≠ .terminal := mem_act.1 hi
    obtain ⟨m1, m2⟩ := initE_mass (σ := σ) hk
    have h1 := hc.site i hk
    rw [m2] at h1
    exact ⟨h1.mass_lo.trans_eq m1.symm, le_trans (by linarith) h1.r_lo⟩
  have hrow : ∀ i ∈ M.act, c ≤ M.mass i * M.t * (M.site i).rExact.im := fun i hi => by
    obtain ⟨a1, a2⟩ := hco i hi
    refine hn.damp.trans ?_
    change P.q * T.t * (P.c_r / 2) ≤ e.portMass i * T.t * (e.curSt.site i).rExact.im
    exact mul_le_mul (mul_le_mul_of_nonneg_right a1 ht.le) (by linarith) (by linarith)
      (mul_nonneg (hq.le.trans a1) ht.le)
  -- the exact inverse
  have hU : IsUnit M.op.det := M.op_isUnit hL (fun i hi => hn.c0.trans_le (hrow i hi)) subset_rfl hmet
  have hres : M.res = e.fullG := rfl
  have hMG : latOp d st.E * e.fullG = 1 := by
    have h1 : M.op = latOp d st.E := mixedOp_eq_latOp hL3 T.t e.curSt e.portMass
    rw [← h1, ← hres]; exact MassState.op_mul_res hU
  have hmet' : ∀ x z : Torus3D H.L, (ResetGeom.torusL1Dist H.L x z : ℝ) / 2 - b ≤
      ResetGeom.collapsedDist H.L e.curSt.terminalSet x z := by
    rw [e.curSt.terminalSet_eq_compl_activeSet]; exact hmet
  have hdterm : ∀ x, x ∉ e.curSt.activeSet → d x = ((e.curSt.site x).a : ℂ) := fun x hx =>
    mixedDiag_term (by by_contra h'; exact hx (mem_act.2 h'))
  have hdec : ∀ i ∈ e.curSt.activeSet, ∀ j ∈ e.curSt.activeSet, ‖e.fullG i j‖ ≤ 6 / c * Real.exp (-(ν * dR i j)) := by
    have h1 := (box_ext_decay e.curSt Finset.univ d st.E hL hn.c0 hn.c12 hn.ν0.le hn.νc hn.νb hmet'
      (fun x _ hx => by rw [hdterm x hx]; exact Complex.ofReal_im _)
      (fun x _ hx => by
        rw [hd, mixedDiag_act (mem_act.1 hx), Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]
        have := hrow x hx
        change c ≤ e.portMass x * T.t * (e.curSt.site x).rExact.im at this
        linarith)).2
    intro i hi j hj
    have h2 : e.fullG i j = cutExt (trimBox Finset.univ e.curSt) d st.E i j := by
      have h3 : boxRes Finset.univ T.t e.curSt e.portMass = cutExt (trimBox Finset.univ e.curSt) d st.E :=
        boxRes_eq_cutExt hL3 _ _ _ _
      rw [← h3, boxRes_univ]; rfl
    rw [h2]; exact h1 i hi j hj
  have hward : ∀ i ∈ e.curSt.activeSet, c * ∑ j ∈ e.curSt.activeSet, ‖e.fullG i j‖ ^ 2 ≤ ‖e.fullG i i‖ := fun i _ =>
    MassState.row_sq_sum_le hL3 (M := M) hU hrow i
  -- the trimmed box and the cuts of the two states agree
  have hkind : ∀ x ∈ B, (h.curSt.site x).kind = (e.curSt.site x).kind := hD.kind
  have htr : trimBox B h.curSt = trimBox B e.curSt := trimBox_congr fun x hx => by rw [hkind x hx]
  have hcuts : trialCuts T B rec m' σ' Kc δc = boxCuts H.κ (trimBox B e.curSt) e.curSt.activeSet y Kc δc := by
    rw [← htr]
    refine boxCuts_congr (A := h.curSt.activeSet) (fun x hx => ?_) y Kc δc
    rw [mem_act, mem_act, hkind x (trimBox_sub _ _ hx)]
  have hG : h.fullG = cutExt (trimBox B e.curSt) y Er := by
    rw [← htr]; exact locInit_fullG hL3 T B Er rec m' σ'
  rw [hcuts] at hs hE he
  -- diagonals
  have hterm : ∀ x ∈ trimBox B e.curSt, x ∉ e.curSt.activeSet → d x = y x ∧ (y x).im = 0 := by
    intro x hx hxa
    have hxB := trimBox_sub _ _ hx
    have k1 : (e.curSt.site x).kind = .terminal := by by_contra h'; exact hxa (mem_act.2 h')
    have a2 : y x = ((e.curSt.site x).a : ℂ) := by
      rw [hy', mixedDiag_term ((hkind x hxB).trans k1), hD.a x hxB]
    rw [a2, hdterm x hxa]
    exact ⟨rfl, Complex.ofReal_im _⟩
  have hact : ∀ x ∈ trimBox B e.curSt, x ∈ e.curSt.activeSet → ‖d x - y x‖ ≤ ε ∧ c ≤ -(y x).im := by
    intro x hx hxa
    have hxB := trimBox_sub _ _ hx
    have k1 := mem_act.1 hxa
    have hS := hD.ini x hxB k1
    obtain ⟨c1, c2⟩ := hco x hxa
    have a2 : y x = ((e.curSt.site x).a : ℂ) - ((e.portMass x * T.t : ℝ) : ℂ) * (h.curSt.site x).rExact := by
      rw [hy', mixedDiag_act (by rw [hkind x hxB]; exact k1), hD.a x hxB, hD.mass x hxB]
    have hnear := hS.near
    constructor
    · have h1 : d x - y x =
          -(((e.portMass x * T.t : ℝ) : ℂ) * ((e.curSt.site x).rExact - (h.curSt.site x).rExact)) := by
        rw [hd, mixedDiag_act k1, a2]; ring
      rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.τ0]
      calc _ ≤ 1 * ε := mul_le_mul hS.τ1 hnear (norm_nonneg _) zero_le_one
        _ = ε := one_mul _
    · have h1 : -(y x).im = e.portMass x * T.t * (h.curSt.site x).rExact.im := by
        rw [a2, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]; ring
      have h2 := (Complex.abs_im_le_norm _).trans hnear
      rw [Complex.sub_im] at h2
      have h3 := (abs_le.1 h2).2
      have h4 := hn.half
      rw [h1]
      exact hn.damp.trans (mul_le_mul (mul_le_mul_of_nonneg_right c1 ht.le) (by linarith) (by linarith)
        (mul_nonneg (hq.le.trans c1) ht.le))
  have hreal := fun x hx hxa => (hterm x hx hxa).2
  have hdamp := fun x hx hxa => (hact x hx hxa).2
  have hε : 0 ≤ ε := hD.hδ
  have hg0 : 0 ≤ X ^ 2 := h6.le.trans hn.X2
  -- the comparison set
  set R := e.curSt.activeSet.filter fun i => ∃ x, (x ∈ T.K_0 ∨ x ∈ T.Q_0) ∧ dR x i < r with hR
  have hRball : ∀ i ∈ R, ∀ v, dR i v < ρ → v ∈ B := fun i hi v hv => by
    obtain ⟨-, x, hx, hd⟩ := Finset.mem_filter.1 hi
    exact hg.ball x hx v (lt_of_le_of_lt (dR_triangle x i v) (by linarith))
  have hself : ∀ x : Torus3D H.L, dR x x = 0 := fun x => by
    unfold dR; rw [ResetGeom.torusL1Dist_self]; norm_num
  have hin : ∀ x, (x ∈ T.K_0 ∨ x ∈ T.Q_0) → x ∈ B := fun x hx =>
    hg.ball x hx x (by rw [hself]; have := hg.r0; linarith)
  have hNB : ((trimBox B e.curSt).card) ≤ nB := (Finset.card_le_card (trimBox_sub _ _)).trans hg.cardB
  have h62 : 6 / c ^ 2 ≤ (X ^ 2) ^ 2 := by
    have h1 : 6 / c ^ 2 ≤ (6 / c) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact h1.trans (pow_le_pow_left₀ h6.le hn.X2 2)
  refine ⟨R, fun i hi => hRball i hi i (by rw [hself]; exact hρ), Finset.filter_subset _ _, fun x hx => hin x (Or.inr hx),
    fun x hx => hin x (Or.inl hx), fun i hi ha => Finset.mem_filter.2 ⟨ha, i, hi, by rw [hself]; exact hg.r0⟩,
    hg.cQ, hg.cardK, hg.cardQ, fun i j hj => ?_, fun i hi => ?_, fun i hi j hj => ?_, fun i hi j hj => ?_, fun i hi ha => ?_, ?_⟩
  · rw [hG]
    unfold cutExt
    exact dite_eq_right fun h' => hj (trimBox_sub _ _ h'.2)
  · rw [hG]
    exact ent_rows e.curSt B d y hL hn.b0 hn.c0 hn.c12 hn.ν0 hn.ν1 hn.νc hn.νb hε hMG
      hdec hward hmet' hreal hdamp (fun x hx hxa => (hterm x hx hxa).1) (fun x hx hxa => (hact x hx hxa).1) hn.dc hn.kc
      hs hE he hn.δ0 h62 (hn.near _ hNB) (Finset.mem_filter.1 hi).1 hn.far (hRball i hi)
  · refine (hdec i hi j hj).trans ((mul_le_of_le_one_right h6.le (Real.exp_le_one_iff.2 ?_)).trans hn.X2)
    exact neg_nonpos.2 (mul_nonneg hn.ν0.le (dR_nonneg i j))
  · rw [hG]
    refine ((box_ext_decay e.curSt B y Er hL hn.c0 hn.c12 hn.ν0.le hn.νc hn.νb hmet' hreal hdamp).2 i hi j hj).trans
      ((mul_le_of_le_one_right h6.le (Real.exp_le_one_iff.2 ?_)).trans hn.X2)
    exact neg_nonpos.2 (mul_nonneg hn.ν0.le (dR_nonneg i j))
  · rw [hG]
    exact ent_tail e.curSt B y Er hL hn.c0 hn.c12 hn.ν0 hn.νc hn.νb hmet' hreal hdamp (mul_nonneg hg0 hn.δ0) hn.tail ha
      fun j hj hd => Finset.mem_filter.2 ⟨hj, i, hi, hd⟩
  · have h1 : tilePhysOp T e = M.op := rfl
    rw [h1, ← hres]; exact MassState.op_mul_res hU

end

end Anderson3D.GapTrans
