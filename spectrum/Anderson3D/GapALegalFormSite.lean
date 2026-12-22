import Anderson3D.GapALegalFormSweep
import Anderson3D.GapALegalRowTile

/-!
# Part A, O1/O2: deletion records in terms of sites

Ports over the same site see the same site kernel, so the Schur term of a deletion only depends on
the deleted mass at each site (`port_schur`). Hence the deletion record of the global ports and the
one of the tile ports (`OrdinaryTile.localJIncrement`) are the same matrix `siteRec` on the sites,
multiplied by the square roots of the respective port weights.
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal
open AndersonTools TrialUpdates
open scoped Matrix

noncomputable section

/-! ### Ports and sites -/

section Abstract

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [DecidableEq Ω]

/-- Schur term of deleted masses `m`, on the sites. -/
def siteSchur (k : Matrix X X ℂ) (m : X → ℂ) : Matrix X X ℂ :=
  k * Matrix.diagonal m * (1 - k * Matrix.diagonal m)⁻¹ * k

/-- Deletion record on the sites. -/
def siteRec (k k' : Matrix X X ℂ) (m : X → ℂ) : Matrix X X ℂ := k' - k - siteSchur k m

/-- **The Schur term only depends on the deleted mass at each site.** -/
theorem port_schur (k : Matrix X X ℂ) (σ : Ω → X) (g : Ω → ℂ) (V : Finset Ω) (x y : X) :
    ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, (k x (σ u.1) * g u.1) *
      ((1 : Matrix {v // v ∈ V} {v // v ∈ V} ℂ) -
        Matrix.of fun (u v : {v // v ∈ V}) => g u.1 * g v.1 * k (σ u.1) (σ v.1))⁻¹ u v * (g v.1 * k (σ v.1) y) =
      siteSchur k (fun z => ∑ v ∈ V, if σ v = z then g v ^ 2 else 0) x y := by
  let B : Matrix {v // v ∈ V} X ℂ := Matrix.of fun u z => if σ u.1 = z then g u.1 else 0
  have hBk : ∀ (N : Matrix X X ℂ) u z, (B * N) u z = g u.1 * N (σ u.1) z := fun N u z => by
    simp [B, Matrix.mul_apply]
  have hkB : ∀ (N : Matrix X X ℂ) z u, (N * Bᵀ) z u = N z (σ u.1) * g u.1 := fun N z u => by
    simp [B, Matrix.mul_apply]
  have h1 : (Matrix.of fun u v : {v // v ∈ V} => g u.1 * g v.1 * k (σ u.1) (σ v.1)) = B * (k * Bᵀ) := by
    ext u v
    rw [Matrix.of_apply, ← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hBk]
    simp only [B, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  have h2 : Bᵀ * B = Matrix.diagonal (fun z => ∑ v ∈ V, if σ v = z then g v ^ 2 else 0) := by
    ext z z'
    rw [Matrix.mul_apply, Matrix.diagonal_apply, ← Finset.sum_coe_sort V]
    by_cases hz : z = z'
    · subst hz
      simp only [↓reduceIte, B, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    · rw [ite_eq_right hz]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp only [B, Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with h3 h4
      · exact absurd (h3.symm.trans h4) hz
      all_goals ring
  have hpush : (1 - B * (k * Bᵀ))⁻¹ * B = B * (1 - (k * Bᵀ) * B)⁻¹ := by
    have hd : (1 - B * (k * Bᵀ)).det = (1 - (k * Bᵀ) * B).det := Matrix.det_one_sub_mul_comm _ _
    by_cases hu : IsUnit (1 - B * (k * Bᵀ)).det
    · have hu' : IsUnit (1 - (k * Bᵀ) * B).det := hd ▸ hu
      have e : B * (1 - (k * Bᵀ) * B) = (1 - B * (k * Bᵀ)) * B := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      calc _ = (1 - B * (k * Bᵀ))⁻¹ * (B * (1 - (k * Bᵀ) * B)) * (1 - (k * Bᵀ) * B)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.mul_one]
        _ = _ := by rw [e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    · have hu' : ¬ IsUnit (1 - (k * Bᵀ) * B).det := hd ▸ hu
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.nonsing_inv_apply_not_isUnit _ hu',
        Matrix.zero_mul, Matrix.mul_zero]
  have hR : siteSchur k (fun z => ∑ v ∈ V, if σ v = z then g v ^ 2 else 0) =
      (k * Bᵀ) * (1 - B * (k * Bᵀ))⁻¹ * (B * k) := by
    unfold siteSchur
    rw [← h2]
    calc _ = k * Bᵀ * (B * (1 - (k * Bᵀ) * B)⁻¹) * k := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hpush]; simp only [Matrix.mul_assoc]
  rw [hR, h1, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hBk, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by rw [hkB]

/-- **A deletion record is the site record times the port weights.** -/
theorem recordJ_site {S' V : Finset Ω} {K K' : Matrix Ω Ω ℂ} {k k' : Matrix X X ℂ} {σ : Ω → X}
    {g : Ω → ℂ} (hK : ∀ a, a ∈ S' ∨ a ∈ V → ∀ b, b ∈ S' ∨ b ∈ V → K a b = g a * g b * k (σ a) (σ b))
    (hK' : ∀ a ∈ S', ∀ b ∈ S', K' a b = g a * g b * k' (σ a) (σ b)) {p p' : Ω} (hp : p ∈ S')
    (hp' : p' ∈ S') :
    recordJ S' V K K' p p' = g p * g p' *
      siteRec k k' (fun z => ∑ v ∈ V, if σ v = z then g v ^ 2 else 0) (σ p) (σ p') := by
  have hpiv : (1 : Matrix {v // v ∈ V} {v // v ∈ V} ℂ) - pivotBlock V K =
      1 - Matrix.of fun u v => g u.1 * g v.1 * k (σ u.1) (σ v.1) := by
    congr 1; ext u v; exact hK _ (Or.inr u.2) _ (Or.inr v.2)
  unfold recordJ siteRec
  rw [ite_eq_left ⟨hp, hp'⟩, hK' p hp p' hp', hK p (Or.inl hp) p' (Or.inl hp'), hpiv,
    Matrix.sub_apply, Matrix.sub_apply, ← port_schur k σ g V, mul_sub, mul_sub]
  congr 1
  generalize ((1 : Matrix {v // v ∈ V} {v // v ∈ V} ℂ) - Matrix.of _)⁻¹ = N
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hK p (Or.inl hp) _ (Or.inr u.2), hK _ (Or.inr v.2) p' (Or.inl hp')]
  ring

end Abstract

/-! ### Global ports -/

section Global

variable {L : ℕ} [NeZero L]

/-- Site kernel, zero off the surviving sites. -/
def siteK (M : MassState L) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  Matrix.of fun x y => if x ∈ M.act ∧ y ∈ M.act then massK M x y else 0

/-- Every surviving site has mass `1` or `q`; the mass of the others is `0`. -/
structure TwoMass (q : ℝ) (M : MassState L) : Prop where
  act : ∀ i ∈ M.act, M.mass i = 1 ∨ M.mass i = q
  off : ∀ i, i ∉ M.act → M.mass i = 0

variable {A₀ : Finset (Torus3D L)} {w q : ℝ}

lemma alive_act {M : MassState L} : ∀ {p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}, p ∈ portAlive A₀ M →
    portSiteOf p ∈ M.act
  | .inl _, h => (mem_portAlive.1 h).1
  | .inr _, h => mem_portAlive.1 h

lemma sum_alive {M : MassState L} (hM : TwoMass q M) (hA : M.act ⊆ A₀) (hwq : w + q = 1) (hq1 : q ≠ 1)
    (x : Torus3D L) :
    ∑ v ∈ portAlive A₀ M, (if portSiteOf v = x then portMu w q v else 0) = M.mass x := by
  classical
  unfold portAlive
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  by_cases hx : x ∈ M.act
  · have hs : ∀ c : ℝ, ∑ i : {i // i ∈ A₀}, (if i.1 = x then c else 0) = c := fun c => by
      rw [Finset.sum_coe_sort A₀ (fun i => if i = x then c else 0), Finset.sum_ite_eq' A₀ x,
        ite_eq_left (hA hx)]
    have e2 : ∀ i : {i // i ∈ A₀}, (if PortOn M (Sum.inr i) then
        (if portSiteOf (Sum.inr i) = x then portMu w q (Sum.inr i) else 0) else 0) =
          if i.1 = x then q else 0 := fun i => by
      by_cases h : i.1 = x
      · rw [ite_eq_left (show PortOn M (Sum.inr i) from (h ▸ hx : i.1 ∈ M.act)),
          ite_eq_left (show portSiteOf (Sum.inr i) = x from h), ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right (show ¬ portSiteOf (Sum.inr i) = x from h), ite_self]
    have e1 : ∀ i : {i // i ∈ A₀}, (if PortOn M (Sum.inl i) then
        (if portSiteOf (Sum.inl i) = x then portMu w q (Sum.inl i) else 0) else 0) =
          if i.1 = x then (if M.mass x = 1 then w else 0) else 0 := fun i => by
      by_cases h : i.1 = x
      · rw [ite_eq_left h, ite_eq_left (show portSiteOf (Sum.inl i) = x from h)]
        by_cases h1 : M.mass x = 1
        · rw [ite_eq_left h1, ite_eq_left (show PortOn M (Sum.inl i) from
            (⟨h ▸ hx, h ▸ h1⟩ : i.1 ∈ M.act ∧ M.mass i.1 = 1))]
          rfl
        · rw [ite_eq_right h1]
          split_ifs with h2
          · exact absurd (h ▸ h2.2) h1
          · rfl
      · rw [ite_eq_right h, ite_eq_right (show ¬ portSiteOf (Sum.inl i) = x from h), ite_self]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i, hs, hs]
    rcases hM.act x hx with h | h
    · rw [h, ite_eq_left rfl, hwq]
    · rw [h, ite_eq_right hq1, zero_add]
  · rw [hM.off x hx, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro i _
      split_ifs with h1 h2
      · exact absurd (h2 ▸ alive_act (mem_portAlive.2 h1)) hx
      all_goals rfl
    · intro i _
      split_ifs with h1 h2
      · exact absurd (h2 ▸ alive_act (mem_portAlive.2 h1)) hx
      all_goals rfl

/-- Square root of the port weight. -/
def rootMu (w q : ℝ) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : ℂ := ((Real.sqrt (portMu w q p) : ℝ) : ℂ)

omit [NeZero L] in
lemma portMu_nn (hw : 0 ≤ w) (hq : 0 ≤ q) (p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}) : 0 ≤ portMu w q p := by
  rcases p with p | p
  · exact hw
  · exact hq

lemma portK_site {M : MassState L} {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}} (hp : p ∈ portAlive A₀ M)
    (hp' : p' ∈ portAlive A₀ M) :
    portK A₀ w q M p p' = rootMu w q p * rootMu w q p' * siteK M (portSiteOf p) (portSiteOf p') := by
  unfold portK siteK
  rw [Matrix.of_apply, Matrix.of_apply, ite_eq_left ⟨hp, hp'⟩,
    ite_eq_left ⟨alive_act hp, alive_act hp'⟩]
  rfl

/-- **Deletion record of the global ports.** -/
theorem global_rec {M M' : MassState L} (hw : 0 ≤ w) (hq : 0 ≤ q) (hwq : w + q = 1) (hq1 : q ≠ 1)
    (hM : TwoMass q M) (hM' : TwoMass q M') (hA : M.act ⊆ A₀) (hA' : M'.act ⊆ A₀)
    (hS : portAlive A₀ M' ⊆ portAlive A₀ M) {p p' : {i // i ∈ A₀} ⊕ {i // i ∈ A₀}}
    (hp : p ∈ portAlive A₀ M') (hp' : p' ∈ portAlive A₀ M') :
    recordJ (portAlive A₀ M') (portAlive A₀ M \ portAlive A₀ M') (portK A₀ w q M) (portK A₀ w q M') p p' =
      rootMu w q p * rootMu w q p' * siteRec (siteK M) (siteK M')
        (fun z => ((M.mass z - M'.mass z : ℝ) : ℂ)) (portSiteOf p) (portSiteOf p') := by
  have hsub : ∀ a, a ∈ portAlive A₀ M' ∨ a ∈ portAlive A₀ M \ portAlive A₀ M' → a ∈ portAlive A₀ M :=
    fun a h => h.elim (fun h => hS h) fun h => (Finset.mem_sdiff.1 h).1
  rw [recordJ_site (σ := portSiteOf) (g := rootMu w q) (k := siteK M) (k' := siteK M')
    (fun a ha b hb => portK_site (hsub a ha) (hsub b hb)) (fun a ha b hb => portK_site ha hb) hp hp']
  congr 3
  funext z
  have h1 := sum_alive (w := w) hM hA hwq hq1 z
  have h2 := sum_alive (w := w) hM' hA' hwq hq1 z
  have h3 := Finset.sum_sdiff (f := fun v => if portSiteOf v = z then portMu w q v else 0) hS
  rw [h1, h2] at h3
  rw [← eq_sub_iff_add_eq.2 h3]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · unfold rootMu
    rw [← Complex.ofReal_pow, Real.sq_sqrt (portMu_nn hw hq v)]
  · simp

end Global

/-! ### Tile ports -/

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Square root of the weight of a tile port. -/
def tileRoot (T : TileConfig P H s l) (st : TileExecState P H T) (a : PortIdx T) : ℂ :=
  ((Real.sqrt (tilePortMass2 T st a) : ℝ) : ℂ)

/-- The kernel of the tile is the site kernel of its state. -/
theorem physH_sq {st : TileExecState P H T} (h : ExecOK T st) (x y : Torus3D H.L) :
    tilePhysH T st x y ^ 2 = siteK (ofExec T st) x y := by
  have hact : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  unfold tilePhysH siteK
  rw [Matrix.of_apply, hact]
  split_ifs with hxy
  · have ht : ((Real.sqrt T.t : ℝ) : ℂ) ^ 2 = (T.t : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt T.t_pos.le]
    rw [mul_pow, ht]
    unfold tilePhysW TrialUpdates.physW massK
    have hAx := (ofExec_A (T := T) hxy.1).trans (h.hsqA x hxy.1).symm
    have hAy := (ofExec_A (T := T) hxy.2).trans (h.hsqA y hxy.2).symm
    by_cases he : x = y
    · subst he
      rw [ite_eq_left rfl]
      congr 2
      unfold massWd
      by_cases hk : (st.curSt.site x).kind = .coupled
      · have hk' : ((ofExec T st).site x).kind = .coupled := hk
        rw [ite_eq_left hk', MassState.U_eq, hAx, ofExec_res h.hHG]
        unfold MassState.rho
        rw [ite_eq_left hk']
        simp only [hk, decide_true, and_self, ↓reduceIte]
        change _ = _ - (st.curSt.site x).rExact
        ring
      · have hk' : ¬ ((ofExec T st).site x).kind = .coupled := hk
        have hA : (((ofExec T st).site x).ℓ : ℂ) = (ofExec T st).A x := by
          unfold MassState.A; rw [ite_eq_right hk']
        rw [ite_eq_right hk', hA, hAx, ofExec_res h.hHG]
        simp only [hk, decide_false, Bool.false_eq_true, and_false, ↓reduceIte]
        ring
    · rw [ite_eq_right he, hAx, hAy, ofExec_res h.hHG, ite_eq_right (fun h => he h.1)]
      change _ = (T.t : ℂ) * _ * _ * _
      ring
  · ring

lemma entryK_site {st : TileExecState P H T} (h : ExecOK T st) (a b : PortIdx T) :
    entryK (tilePortT T st) a b =
      tileRoot T st a * tileRoot T st b * siteK (ofExec T st) (portSite T a) (portSite T b) := by
  unfold entryK tilePortT portT tileRoot
  rw [mul_pow, physH_sq h, ← Complex.ofReal_pow, mul_pow, qrt_sq, qrt_sq, Complex.ofReal_mul]

/-- Masses of the slots of a tile during the trial. -/
structure SlotInv (T : TileConfig P H s l) (e : Torus3D H.L → ℝ) (st : TileExecState P H T) : Prop where
  slot : ∀ x ∈ T.slotList, x ∈ st.curSt.activeSet →
    (x ∈ st.remSlots ∧ st.portMass x = 1) ∨ (x ∉ st.remSlots ∧ st.portMass x = P.q)
  other : ∀ x, x ∉ T.slotList → x ∈ st.curSt.activeSet → x ∉ st.remSlots ∧ st.portMass x = e x
  two : ∀ x, x ∉ T.slotList → x ∈ st.curSt.activeSet → e x = 1 ∨ e x = P.q

lemma SlotInv.rem_one {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (h : SlotInv T e st)
    {x : Torus3D H.L} (ha : x ∈ st.curSt.activeSet) (hr : x ∈ st.remSlots) : st.portMass x = 1 := by
  by_cases hs : x ∈ T.slotList
  · rcases h.slot x hs ha with h1 | h1
    · exact h1.2
    · exact absurd hr h1.1
  · exact absurd hr (h.other x hs ha).1

lemma exec_mass {st : TileExecState P H T} {x : Torus3D H.L} :
    (ofExec T st).mass x = if x ∈ st.curSt.activeSet then st.portMass x else 0 := rfl

lemma SlotInv.twoMass {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (h : SlotInv T e st) :
    TwoMass P.q (ofExec T st) := by
  have hact : (ofExec T st).act = st.curSt.activeSet := ofAcc_act _ _ _
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [hact] at hi
    rw [exec_mass, ite_eq_left hi]
    by_cases hs : i ∈ T.slotList
    · exact (h.slot i hs hi).imp (·.2) (·.2)
    · rw [(h.other i hs hi).2]; exact h.two i hs hi
  · rw [hact] at hi; rw [exec_mass, ite_eq_right hi]

lemma SlotInv.mass2_nn {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (h : SlotInv T e st)
    (a : PortIdx T) : 0 ≤ tilePortMass2 T st a := by
  have hw := P.hw_pos.le
  have hq := P.hq0.le
  have hm : portSite T a ∈ st.curSt.activeSet → 0 ≤ st.portMass (portSite T a) := fun ha => by
    have h1 := h.twoMass.act (portSite T a) (by rw [show (ofExec T st).act = _ from ofAcc_act _ _ _]; exact ha)
    rw [exec_mass, ite_eq_left ha] at h1
    rcases h1 with h1 | h1 <;> rw [h1]
    · exact zero_le_one
    · exact hq
  unfold tilePortMass2
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact hw
  · exact hq
  · exact le_rfl
  · exact hm h1
  · exact le_rfl

/-- Weights of the ports over one site of `Q_0`. -/
lemma sum_tile_ports {e : Torus3D H.L → ℝ} {st : TileExecState P H T} (h : SlotInv T e st)
    (x : Torus3D H.L) :
    ∑ a : PortIdx T, (if portSite T a = x then tilePortMass2 T st a else 0) =
      if x ∈ T.Q_0 then (ofExec T st).mass x else 0 := by
  rw [portSite_sum_eq_sum_res_add_bit]
  have e1 : ∀ y : {x // x ∈ T.Q_0},
      ((if portSite T (resPortOf T y.1 y.2) = x then tilePortMass2 T st (resPortOf T y.1 y.2) else 0) +
        (if portSite T (bitPortOf T y.1 y.2) = x then tilePortMass2 T st (bitPortOf T y.1 y.2) else 0)) =
        if y.1 = x then (ofExec T st).mass x else 0 := fun y => by
    rw [portSite_resPortOf, portSite_bitPortOf]
    by_cases hy : y.1 = x
    · simp only [hy, ↓reduceIte]
      unfold tilePortMass2
      rw [exec_mass, portSite_resPortOf, portSite_bitPortOf, portIsBit_resPortOf, portIsBit_bitPortOf]
      by_cases ha : x ∈ st.curSt.activeSet
      · by_cases hr : x ∈ st.remSlots
        · simp only [ha, hr, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]
          rw [h.rem_one ha hr]; linarith [P.hwq]
        · simp [ha, hr]
      · simp [ha]
    · simp [hy]
  rw [Finset.sum_congr rfl fun y _ => e1 y,
    Finset.sum_coe_sort T.Q_0 (fun y => if y = x then (ofExec T st).mass x else 0),
    Finset.sum_ite_eq' T.Q_0 x]

/-- **Deletion record of the tile ports**, for a step that deletes the ports `V` and keeps the
weights of the others. -/
theorem local_rec {e : Torus3D H.L → ℝ} {st pre : TileExecState P H T} (h : ExecOK T st)
    (h' : ExecOK T pre) (hI : SlotInv T e st) (hI' : SlotInv T e pre) {V : Finset (PortIdx T)}
    (hV : ∀ a, tilePortMass2 T pre a = if a ∈ V then 0 else tilePortMass2 T st a)
    (hoff : ∀ x, x ∉ T.Q_0 → (ofExec T pre).mass x = (ofExec T st).mass x)
    {a b : PortIdx T} (ha : 0 < tilePortMass2 T pre a) (hb : 0 < tilePortMass2 T pre b) :
    localJIncrement T st pre V a b = tileRoot T st a * tileRoot T st b *
      siteRec (siteK (ofExec T st)) (siteK (ofExec T pre))
        (fun z => (((ofExec T st).mass z - (ofExec T pre).mass z : ℝ) : ℂ))
        (portSite T a) (portSite T b) := by
  classical
  have hnV : ∀ a, 0 < tilePortMass2 T pre a → a ∉ V := fun a h hc => by
    rw [hV, ite_eq_left hc] at h; exact lt_irrefl _ h
  let S' : Finset (PortIdx T) := Finset.univ.filter fun a => 0 < tilePortMass2 T pre a ∧ a ∉ V
  have hmem : ∀ a, 0 < tilePortMass2 T pre a → a ∈ S' := fun a h => by simp [S', h, hnV a h]
  have hrec : localJIncrement T st pre V a b =
      recordJ S' V (entryK (tilePortT T st)) (entryK (tilePortT T pre)) a b := by
    have e1 : localJIncrement T st pre V a b = if 0 < tilePortMass2 T pre a ∧ 0 < tilePortMass2 T pre b ∧
        a ∉ V ∧ b ∉ V then (entryK (tilePortT T pre) a b - entryK (tilePortT T st) a b) -
          ∑ u : {v // v ∈ V}, ∑ v : {v // v ∈ V}, entryK (tilePortT T st) a u.1 *
            (1 - pivotBlock V (entryK (tilePortT T st)))⁻¹ u v * entryK (tilePortT T st) v.1 b
        else 0 := rfl
    rw [e1, ite_eq_left ⟨ha, hb, hnV a ha, hnV b hb⟩]
    unfold recordJ
    rw [ite_eq_left ⟨hmem a ha, hmem b hb⟩]
  have hroot : ∀ a ∈ S', tileRoot T pre a = tileRoot T st a := fun a ha => by
    unfold tileRoot; rw [hV, ite_eq_right (Finset.mem_filter.1 ha).2.2]
  rw [hrec, recordJ_site (σ := portSite T) (g := tileRoot T st) (k := siteK (ofExec T st))
    (k' := siteK (ofExec T pre)) (fun a _ b _ => entryK_site h a b)
    (fun a ha b hb => by rw [entryK_site h', hroot a ha, hroot b hb]) (hmem a ha) (hmem b hb)]
  congr 3
  funext z
  have h1 := sum_tile_ports hI z
  have h2 := sum_tile_ports hI' z
  have h3 : (ofExec T st).mass z - (ofExec T pre).mass z =
      ∑ v ∈ V, if portSite T v = z then tilePortMass2 T st v else 0 := by
    have h4 : ∑ a : PortIdx T, (if portSite T a = z then tilePortMass2 T st a else 0) -
        ∑ a : PortIdx T, (if portSite T a = z then tilePortMass2 T pre a else 0) =
          ∑ v ∈ V, if portSite T v = z then tilePortMass2 T st v else 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V),
        Finset.sum_eq_zero (s := Finset.univ.filter fun a => a ∉ V), add_zero]
      · refine Finset.sum_congr (by ext a; simp) fun a ha => ?_
        rw [hV, ite_eq_left ha]; split_ifs <;> ring
      · intro a ha
        rw [hV, ite_eq_right (Finset.mem_filter.1 ha).2, sub_self]
    rw [← h4, h1, h2]
    split_ifs with hz
    · rfl
    · rw [hoff z hz, sub_self, sub_self]
  rw [h3]; push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · unfold tileRoot
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hI.mass2_nn v)]
  · simp

end Tile

end

end Anderson3D.GapALegalForm
