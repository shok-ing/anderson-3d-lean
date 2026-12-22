import Anderson3D.PrefixLimInv
import Anderson3D.GapTransInd
import Anderson3D.GapBIn6
import Anderson3D.GapLocRstep

/-!
# The box operators of the run

Every operator which a stage inverts on a finite box is a box operator (`IsBox`) with damping `const * t`:

* `isBox_heat`, `isBox_entry`, `isBox_pre`, `isBox_post` : the box of a heat step, before, during and after the installation, at
  every state with `RichInvariant` and every real energy;
* `isBox_trim`, `isBox_tile` : the trimmed box of a tile at the entering stored state of a trial (`StoredEntry` data);
* `isBox_reset` : the boxes of the stored reset.

`tame_cut_inv`, `stableOn_osc_cut` : hence the inverses converge and the oscillation tests are stable, in a chart of the box, if the
diagonal and the energy converge. No bound on the inverses enters.
`tame_G_full` : the running inverse of the heat step, without the update formula.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.GapLoc
open Anderson3D.AdaptiveHeat Anderson3D.HeatExec Anderson3D.GapCRow
open AndersonTools AndersonTools.Freedman

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

section Cut

variable {L : ℕ} [NeZero L] {Q : Finset (Torus3D L)} {y : Torus3D L → ℂ}

omit [Fintype n] in
lemma cut_energy (y : Torus3D L → ℂ) (E : ℝ) (e : n ≃ {x // x ∈ Q}) :
    (cutSchrodingerMat L Q y E).submatrix e e = (cutSchrodingerMat L Q y 0).submatrix e e - (E : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [cutSchrodingerMat, Matrix.submatrix_apply, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_zero, sub_zero]; ring
  · simp [cutSchrodingerMat, e.injective.eq_iff, hij]

omit [Fintype n] in
/-- **A cut lattice operator is a box operator at every real energy.** -/
theorem isBox_cut {c b : ℝ} (T : Finset (Torus3D L)) (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L)
    (h1 : ∀ x ∈ Q, x ∈ T → ∀ w : Torus3D L, torusAdj L x w → w ∈ Q) (h2 : ∀ x ∈ Q, x ∈ T → (y x).im = 0)
    (h3 : ∀ x ∈ Q, x ∉ T → c ≤ -(y x).im)
    (h4 : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L T x z) (e : n ≃ {x // x ∈ Q}) (E : ℝ) :
    IsBox c ((cutSchrodingerMat L Q y E).submatrix e e) := by
  rw [cut_energy]
  exact IsBox.sub_energy ⟨L, inferInstance, Q, T, y, b, e, hL, h1, h2, h3, h4, rfl⟩ E

/-- The extended inverse in a chart. -/
lemma cutExt_chart (y : Torus3D L → ℂ) (E : ℝ) (e : n ≃ {x // x ∈ Q}) (i j : n) :
    cutExt Q y E (e i).1 (e j).1 = ((cutSchrodingerMat L Q y E).submatrix e e)⁻¹ i j := by
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_apply]
  exact dite_eq_left ⟨(e i).2, (e j).2⟩

omit [Fintype n] in
/-- A reply changes one diagonal entry. -/
lemma cut_update (y : Torus3D L → ℂ) (E : ℝ) (e : n ≃ {x // x ∈ Q}) (a : n) (ξ : ℂ) :
    (cutSchrodingerMat L Q (Function.update y (e a).1 (y (e a).1 + ξ)) E).submatrix e e =
      (cutSchrodingerMat L Q y E).submatrix e e + Matrix.diagonal (Pi.single a ξ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = a
    · subst hi; simp [cutSchrodingerMat]; ring
    · have : (e i).1 ≠ (e a).1 := fun h => hi (e.injective (Subtype.ext h))
      simp [cutSchrodingerMat, hi, this]
  · simp [cutSchrodingerMat, e.injective.eq_iff, hij]

end Cut

/-! ## Heat boxes -/

section Heat

variable {L : ℕ} [NeZero L]

omit [Fintype n] in
/-- **The box of a heat step**, with the sites `S` made real: `S` is small and near the core. -/
theorem isBox_heat (D : HeatEntryData L) (ht_ok : HeatAprioriClockOK D.c_D D.C_in D.C_met D.inp.t) (S : Finset (Torus3D L))
    (hS : S ⊆ D.inp.A0) (hcard : (S.card : ℝ) ≤ 2 * D.inp.t ^ (-(103 / 100 : ℝ)))
    (hloc : ∀ x ∈ S, ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ)) (y : Torus3D L → ℂ)
    (hreal : ∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ S → (y x).im = 0)
    (hdamp : ∀ x ∈ D.inp.A0 \ S, D.c_D * D.inp.t ≤ -(y x).im) (e : n ≃ {x // x ∈ D.inp.Q}) (E : ℝ) :
    IsBox (D.c_D * D.inp.t) ((cutSchrodingerMat L D.inp.Q y E).submatrix e e) := by
  have ht0 := D.inp.ht_pos
  have ht1 : D.inp.t ≤ 1 := ht_ok.1.trans (by norm_num)
  have hp : 0 < D.inp.t ^ (-(103 / 100 : ℝ)) := Real.rpow_pos_of_pos ht0 _
  have hC := D.hCmet_nn
  have hBn : 0 ≤ (D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ)) := by positivity
  have hmem : ∀ x ∈ D.inp.Q, (x ∈ D.inp.Q \ (D.inp.A0 \ S) ↔ x ∉ D.inp.A0 \ S) := fun x hx => by
    rw [Finset.mem_sdiff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  refine isBox_cut (b := (D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ))) (D.inp.Q \ (D.inp.A0 \ S)) ?_ ?_
    (fun x hx hT => hreal x hx ((hmem x hx).1 hT)) (fun x hx hT => hdamp x (by by_contra h; exact hT ((hmem x hx).2 h))) ?_ e E
  · have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * ((D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ))) by positivity)
    have h1 : (4 * (Nat.ceil (2 * ((D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 : ℝ) ≤
        10 * (D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ)) + 20 := by nlinarith
    exact_mod_cast (h1.trans ht_ok.2.2.1).trans_lt D.hL_large
  · intro x hx hT w hadj
    have hxn := (hmem x hx).1 hT
    by_cases hxA : x ∈ D.inp.A0
    · have hxS : x ∈ S := by by_contra h; exact hxn (Finset.mem_sdiff.2 ⟨hxA, h⟩)
      obtain ⟨b, hb, hxb⟩ := hloc x hxS
      have h1le : (1 : ℝ) ≤ D.inp.t ^ (-4 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
      have htri : (torusL1Dist L w b : ℝ) ≤ (torusL1Dist L w x : ℝ) + (torusL1Dist L x b : ℝ) := by
        exact_mod_cast torusL1Dist_triangle L w x b
      have hwx : torusL1Dist L w x = 1 := by rw [torusL1Dist_comm]; exact hadj
      exact D.hB_nbhd b hb w (by rw [hwx] at htri; push_cast at htri; linarith)
    · exact D.hno_cut_term x hx hxA w hadj
  · have hQ : D.inp.Q \ (D.inp.A0 \ S) = (D.inp.Q \ D.inp.A0) ∪ S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ D.inp.A0
        · exact Or.inr (by by_contra h4; exact h2 ⟨h3, h4⟩)
        · exact Or.inl ⟨h1, h3⟩
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨h1, fun h => h2 h.1⟩
        · exact ⟨D.inp.hA0_sub_Q (hS h1), fun h => h.2 h1⟩
    intro x z
    rw [hQ]
    have h1 := collapsedDist_union_ge_sub_two_card D.hL3 (D.inp.Q \ D.inp.A0) S x z
    have h0 := D.hmetric0 x z
    linarith

variable {ctx : HeatExecCtx L} {r : RichHeatState ctx}

omit [Fintype n] in
/-- At entry. -/
theorem isBox_entry (ctx : HeatExecCtx L) (e : n ≃ {x // x ∈ ctx.D.inp.Q}) (E : ℝ) :
    IsBox (ctx.D.c_D * ctx.D.inp.t) ((cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E).submatrix e e) :=
  isBox_heat ctx.D ctx.ht_ok.1 ∅ (Finset.empty_subset _)
    (by rw [Finset.card_empty, Nat.cast_zero]; have := Real.rpow_pos_of_pos ctx.D.inp.ht_pos (-(103 / 100 : ℝ)); linarith)
    (fun x hx => absurd hx (Finset.notMem_empty x)) _
    (fun x hx h => ctx.D.hreal_T0 x hx fun h' => h (by rwa [Finset.sdiff_empty]))
    (fun x hx => (ctx.D.hdamp_A0 x (by rwa [Finset.sdiff_empty] at hx)).1) e E

lemma ext_card (hr : RichInvariant ctx r) : (r.T_ext.card : ℝ) ≤ ctx.D.inp.t ^ (-(103 / 100 : ℝ)) :=
  hr.hT_card.trans (Real.rpow_le_rpow_of_exponent_ge ctx.D.inp.ht_pos (ctx.ht_ok.1.1.trans (by norm_num))
    (by unfold ehPar; norm_num))

lemma ext_sub (hr : RichInvariant ctx r) : r.T_ext ⊆ ctx.D.inp.A0 := fun _ hx =>
  (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hr.hT_sub hx)).1).1

omit [Fintype n] in
/-- With the potential of a state. -/
theorem isBox_pre (hr : RichInvariant ctx r) (e : n ≃ {x // x ∈ ctx.D.inp.Q}) (E : ℝ) :
    IsBox (ctx.D.c_D * ctx.D.inp.t) ((cutSchrodingerMat L ctx.D.inp.Q r.yCur E).submatrix e e) := by
  have hy := hr.y_props ctx
  refine isBox_heat ctx.D ctx.ht_ok.1 r.T_ext (ext_sub hr) ?_ hr.hT_loc _ hy.2.1 (fun x hx => (hy.2.2 x hx).1) e E
  have := ext_card hr
  have := Real.rpow_pos_of_pos ctx.D.inp.ht_pos (-(103 / 100 : ℝ))
  linarith

omit [Fintype n] in
/-- After the installation of the core. -/
theorem isBox_post (hr : RichInvariant ctx r) (e : n ≃ {x // x ∈ ctx.D.inp.Q}) (E : ℝ) :
    IsBox (ctx.D.c_D * ctx.D.inp.t) ((cutSchrodingerMat L ctx.D.inp.Q (ctx.ySharpOf r.yCur) E).submatrix e e) := by
  have hy := hr.ySharp_props ctx
  have ht0 := ctx.D.inp.ht_pos
  have ht1 : ctx.D.inp.t ≤ 1 := ctx.ht_ok.1.1.trans (by norm_num)
  refine isBox_heat ctx.D ctx.ht_ok.1 (ctx.D.inp.B ∪ r.T_ext) (Finset.union_subset ctx.D.inp.hB_sub_A0 (ext_sub hr)) ?_ ?_ _
    hy.2.1 hy.2.2 e E
  · have h1 : ((ctx.D.inp.B ∪ r.T_ext).card : ℝ) ≤ (ctx.D.inp.B.card : ℝ) + (r.T_ext.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : ctx.D.inp.t ^ (-nuPar) ≤ ctx.D.inp.t ^ (-(103 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold nuPar; norm_num)
    linarith [ctx.D.inp.hB_card, ext_card hr]
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨x, h, by rw [torusL1Dist_self, Nat.cast_zero]; exact Real.rpow_nonneg ht0.le _⟩
    · exact hr.hT_loc x h

end Heat

/-! ## Tile boxes and reset boxes -/

section Trim

variable {L : ℕ} [NeZero L]

omit [Fintype n] in
/-- **Trimmed box of a state.** -/
theorem isBox_trim (st : GlobalStageState L) (B : Finset (Torus3D L)) (y : Torus3D L → ℂ) {b c : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hreal : ∀ x ∈ trimBox B st, x ∉ st.activeSet → (y x).im = 0)
    (hdamp : ∀ x ∈ trimBox B st, x ∈ st.activeSet → c ≤ -(y x).im) (e : n ≃ {x // x ∈ trimBox B st}) (E : ℝ) :
    IsBox c ((cutSchrodingerMat L (trimBox B st) y E).submatrix e e) := by
  have hTA : ∀ x, x ∈ st.terminalSet ↔ x ∉ st.activeSet := fun x => by
    rw [st.terminalSet_eq_compl_activeSet, Finset.mem_compl]
  exact isBox_cut st.terminalSet hL
    (fun x hx hxT w hadj => by
      by_contra hw; exact (hTA x).1 hxT (trim_no_cut (by omega) B st hx hw hadj).1)
    (fun x hx hxT => hreal x hx ((hTA x).1 hxT))
    (fun x hx hxT => hdamp x hx (by by_contra h; exact hxT ((hTA x).2 h))) hmet e E

omit [Fintype n] in
/-- **Boxes of the stored reset**, at any vector `r` with positive imaginary part on the box. -/
theorem isBox_reset (st : GlobalStageState L) (B : Finset (Torus3D L)) (r : Torus3D L → ℂ) {b c : ℝ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hr : ∀ i ∈ trimBox B st, i ∈ st.activeSet → c ≤ st.t * (r i).im) (e : n ≃ {x // x ∈ trimBox B st}) (E : ℝ) :
    IsBox c ((cutSchrodingerMat L (trimBox B st) (withR st r).physDiag E).submatrix e e) := by
  refine isBox_trim st B _ hL hmet (fun x _ hxa => ?_) (fun x hx hxa => ?_) e E
  · rw [physDiag_terminal (st := withR st r) hxa]; exact Complex.ofReal_im _
  · rw [physDiag_active (st := withR st r) hxa]
    have h := hr x hx hxa
    change c ≤ -(((st.site x).a : ℂ) - (st.t : ℂ) * r x).im
    simpa using h

end Trim

section Tile

open Anderson3D.GapTrans Anderson3D.GapA.Exec Anderson3D.GapALegal Anderson3D.OrdinaryTile.GapAPre

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {B : Finset (Torus3D H.L)}
  {st : GlobalStageState H.L} {m m' : Torus3D H.L → ℝ} {σ σ' : Torus3D H.L → Bool} {rec : Torus3D H.L → SiteData}
  {X η A u0 C1 ρ N Er : ℝ} {K : RowConst}

omit [Fintype n] in
/-- **The box operator of a trial at its entering stored state**, at every energy. -/
theorem isBox_tile (I : TrialIn T X η A u0 K B Er st m σ rec m' σ') (h : TransSmall T X η A C1 u0 ρ N K)
    (e : n ≃ {x // x ∈ trimBox B (locInit T B 0 rec m' σ').curSt}) (E : ℝ) :
    IsBox (P.q * T.t * (P.c_r / 2)) ((cutSchrodingerMat H.L (trimBox B (locInit T B 0 rec m' σ').curSt)
      (trialDiag T B rec m' σ') E).submatrix e e) := by
  classical
  revert e
  obtain ⟨C0, hc⟩ := I.coord
  obtain ⟨δ, R, h0, h1, hA, -⟩ := I.near
  have hD : EntD T X δ B (initTileExecStateM T st m σ) (locInit T B 0 rec m' σ') :=
    entD_init h.size h0 h1 I.guard hA hc (fun v hv hk => preSiteM_slot v hv hk) I.aux
  set e0 : TileExecState P H T := initTileExecStateM T st m σ
  set h' : TileExecState P H T := locInit T B 0 rec m' σ'
  have hX := h.size.two
  have hq := P.hq0
  have ht := T.t_pos
  have hcr := P.hcr_pos
  have hη := h.size.eta
  have hδ : δ ≤ P.c_r / 2 := by
    have h2 : 2 * X ≤ X ^ 4900 := by
      have h3 : X ^ 2 ≤ X ^ 4900 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h4 : 2 * X * δ ≤ 1 := (mul_le_mul_of_nonneg_right h2 h0).trans h1
    have h5 : δ ≤ (2 * X)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]; linarith
    have h6 : (2 * X)⁻¹ = X⁻¹ / 2 := by rw [mul_inv]; ring
    rw [h6] at h5
    linarith [h.size.cr]
  have hkind : ∀ x ∈ B, (h'.curSt.site x).kind = (e0.curSt.site x).kind := hD.kind
  have htr : trimBox B h'.curSt = trimBox B e0.curSt := GapTrans.trimBox_congr fun x hx => by rw [hkind x hx]
  have hmet : ∀ x z : Torus3D H.L, (torusL1Dist H.L x z : ℝ) / 2 - K.b ≤ collapsedDist H.L e0.curSt.terminalSet x z := by
    rw [e0.curSt.terminalSet_eq_compl_activeSet]
    exact I.met (fun c => match c with
      | .slot k => (⟨0, by have := k.2; omega⟩ : Fin (2 * (T.numSlots - k.val)))
      | .phys _ _ => false) 0 (Nat.zero_le _) rfl
  have key : ∀ (Q : Finset (Torus3D H.L)), Q = trimBox B e0.curSt → ∀ e : n ≃ {x // x ∈ Q},
      IsBox (P.q * T.t * (P.c_r / 2)) ((cutSchrodingerMat H.L Q (trialDiag T B rec m' σ') E).submatrix e e) := by
    rintro Q rfl e
    refine isBox_trim e0.curSt B _ h.L_big hmet (fun x hx hxa => ?_) (fun x hx hxa => ?_) e E
    · have hxB := GapLoc.trimBox_sub _ _ hx
      have k1 : (e0.curSt.site x).kind = .terminal := by by_contra h'; exact hxa (GapTrans.mem_act.2 h')
      change (mixedDiag T.t h'.curSt h'.portMass x).im = 0
      rw [mixedDiag_term ((hkind x hxB).trans k1)]; exact Complex.ofReal_im _
    · have hxB := GapLoc.trimBox_sub _ _ hx
      have k1 := GapTrans.mem_act.1 hxa
      have hk : (preSiteM T st m x).kind ≠ .terminal := k1
      obtain ⟨m1, m2⟩ := initE_mass (σ := σ) hk
      have h2 := hc.site x hk
      rw [m2] at h2
      have c1 : P.q ≤ e0.portMass x := h2.mass_lo.trans_eq m1.symm
      have c2 : P.c_r ≤ (e0.curSt.site x).rExact.im := le_trans (by linarith) h2.r_lo
      have hnear := (hD.ini x hxB k1).near
      have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans hnear)).2
      rw [Complex.sub_im] at h3
      have h4 : -(mixedDiag T.t h'.curSt h'.portMass x).im = e0.portMass x * T.t * (h'.curSt.site x).rExact.im := by
        rw [mixedDiag_act (by rw [hkind x hxB]; exact k1), hD.mass x hxB, Complex.sub_im, Complex.ofReal_im,
          Complex.im_ofReal_mul]; ring
      change _ ≤ -(mixedDiag T.t h'.curSt h'.portMass x).im
      rw [h4]
      exact mul_le_mul (mul_le_mul_of_nonneg_right c1 ht.le) (by linarith) (by linarith) (mul_nonneg (hq.le.trans c1) ht.le)
  exact key _ htr

end Tile

/-! ## Families -/

section Family

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} [∀ κ, NeBot (l κ)] {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {Q : ∀ κ x, Finset (Torus3D (L κ x))} {y : ∀ κ x, Torus3D (L κ x) → ℂ} {e : ∀ κ x, n ≃ {z // z ∈ Q κ x}}

omit [∀ κ, NeBot (l κ)] in
/-- A cut operator in a chart converges if its edges are stable and its diagonal converges. -/
theorem tame_cut (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (e κ x i).1 (e κ x j).1))
    (hy : ∀ i, TameOn l C fun κ x => y κ x (e κ x i).1) :
    TameOn l C fun κ x => (cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix (e κ x) (e κ x) := by
  refine ((hadj.tame.prodMk (TameOn.pi hy)).map_continuous
    (g := fun p : (n → n → Bool) × (n → ℂ) => (Matrix.of fun i j => (if i = j then p.2 i else 0) -
      if p.1 i j then 1 else 0 : Matrix n n ℂ)) ?_).congr fun κ _ => Eventually.of_forall fun x => ?_
  · refine continuous_matrix fun i j => ?_
    simp only [Matrix.of_apply]
    refine Continuous.sub ?_ ?_
    · split_ifs
      · exact (continuous_apply i).comp continuous_snd
      · exact continuous_const
    · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0)).comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
  · ext i j
    rw [chart_apply]
    simp

/-- **Inverses of the box operators converge.** -/
theorem tame_cut_inv (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (e κ x i).1 (e κ x j).1))
    (hy : ∀ i, TameOn l C fun κ x => y κ x (e κ x i).1) {E : ℝ → X → ℝ} (hE : TameOn l C E)
    (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ,
      IsBox c ((cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix (e κ x) (e κ x))) :
    TameOn l C fun κ x => ((cutSchrodingerMat (L κ x) (Q κ x) (y κ x) (E κ x)).submatrix (e κ x) (e κ x))⁻¹ :=
  (tame_box_inv (tame_cut hadj hy) hbox hE).congr fun κ _ => Eventually.of_forall fun x => by rw [cut_energy _ (E κ x)]

/-- **Oscillation tests of the box inverses are stable.** -/
theorem stableOn_osc_cut (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (e κ x i).1 (e κ x j).1))
    (hy : ∀ i, TameOn l C fun κ x => y κ x (e κ x i).1)
    (hbox : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ,
      IsBox c ((cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix (e κ x) (e κ x)))
    {δ : X → ℝ} {δ₀ : ℝ} (hδ : ∀ κ ∈ C, Tendsto δ (l κ) (𝓝 δ₀)) (hδ0 : δ₀ ≠ 0) {a b : ℝ} (hab : a ≤ b) (i j : n) :
    (StableOn l C fun κ x => decide (oscOn a b (fun E =>
      (((cutSchrodingerMat (L κ x) (Q κ x) (y κ x) E).submatrix (e κ x) (e κ x))⁻¹ i j).re) ≤ κ * δ x)) ∧
    StableOn l C fun κ x => decide (oscOn a b (fun E =>
      (((cutSchrodingerMat (L κ x) (Q κ x) (y κ x) E).submatrix (e κ x) (e κ x))⁻¹ i j).im) ≤ κ * δ x) := by
  have h := stableOn_osc_box (tame_cut hadj hy) hbox hδ hδ0 hab i j
  have h1 : ∀ κ x E, (cutSchrodingerMat (L κ x) (Q κ x) (y κ x) E).submatrix (e κ x) (e κ x) =
      (cutSchrodingerMat (L κ x) (Q κ x) (y κ x) 0).submatrix (e κ x) (e κ x) - (E : ℂ) • 1 := fun κ x E => cut_energy _ E _
  simp only [← h1] at h
  exact h

/-- **The running inverse of the heat step** converges with the potential and the energy, whatever the replies were. -/
theorem tame_G_full {ctx : ∀ κ x, HeatExecCtx (L κ x)} {r : ∀ κ x, RichHeatState (ctx κ x)}
    {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}}
    (hr : ∀ κ ∈ C, ∀ᶠ x in l κ, RichInvariant (ctx κ x) (r κ x) ∧ (r κ x).status ≠ .deadBranch)
    (hc : ∀ κ ∈ C, ∃ c₀ > 0, Tendsto (fun x => (ctx κ x).D.c_D * (ctx κ x).D.inp.t) (l κ) (𝓝 c₀))
    (hadj : StableOn l C fun κ x (i j : n) => decide (torusAdj (L κ x) (e κ x i).1 (e κ x j).1))
    (hy : ∀ i, TameOn l C fun κ x => (r κ x).yCur (e κ x i).1) (hE : TameOn l C fun κ x => (r κ x).E_cur) :
    TameOn l C fun κ x => ((r κ x).G_full.submatrix (e κ x) (e κ x) : Matrix n n ℂ) := by
  refine (tame_cut_inv hadj hy hE (box_eventually hc fun κ hκ => (hr κ hκ).mono fun x h =>
    isBox_pre h.1 (e κ x) 0)).congr fun κ hκ => (hr κ hκ).mono fun x h => ?_
  rw [Matrix.inv_submatrix_equiv]
  exact congrArg (fun M : Matrix _ _ ℂ => M.submatrix (e κ x) (e κ x)) (GapBIn.preInv_E_cur h.1 h.2)

end Family

end

end Anderson3D.PrefixLim
