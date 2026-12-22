import Anderson3D.PrefixCouplingRun
import Anderson3D.PrefixErgodic

/-!
# From the run to local fields

* `card_tile_regular`: a tile away from the seam has `b³` sites.
* `SampleMatch`: two samples, seen from two roots, agree in a window (signs, flips, seeds by tile corner).
* `mean_eq_of_sampleMatch`: outputs which agree for matching samples have equal means, for two roots with the
  same position in the grids; the roots may be on different tori.
* `Near`, `prob_mul_of_near`: outputs at far sites are uncorrelated.
* `localField_of_run`: a quantity of finite range which respects the matching of samples is a local field; its
  mean value is the average over the residues of the root of the limits of its means.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixTree

open MeasureTheory Set Filter Topology
open Anderson3D Anderson3D.Operator Anderson3D.Diffu
open Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset Anderson3D.GapA.Exec
  Anderson3D.GapLoc Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapCGlue AndersonTools

noncomputable section

/-! ## 1. Regular tiles -/

/-- A tile away from the seam has `b³` sites. -/
theorem card_tile_regular {L : ℕ} [NeZero L] {G : Grid L} (hb : 0 < G.b) {t w : Fin 3 → ℤ}
    (h : ∀ a, RegAx L G.b (w a + t a)) (hc : IsCorner G.b t w) :
    (G.tile (G.tileOf (coordChart G.o t w))).card = G.b ^ 3 := by
  classical
  have hb' : (0 : ℤ) < G.b := by exact_mod_cast hb
  have hin : ∀ v : Cube G.b, ∀ a, 0 ≤ (w + cubeVec v) a + t a ∧ (w + cubeVec v) a + t a < L := fun v a => by
    have h1 := h a
    have h2 := (v a).2
    have h3 : (8 * (L / G.b / 8) * G.b : ℕ) ≤ L := by
      calc 8 * (L / G.b / 8) * G.b ≤ L / G.b * G.b := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
        _ ≤ L := Nat.div_mul_le_self _ _
    have h4 : (8 * ((L / G.b / 8 : ℕ) : ℤ) * G.b) ≤ L := by exact_mod_cast h3
    change 0 ≤ w a + ((v a).val : ℤ) + t a ∧ w a + ((v a).val : ℤ) + t a < L
    obtain ⟨h5, h6⟩ := h1
    push_cast at h6 h4
    constructor <;> omega
  rw [← card_cube G.b, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun v _ => coordChart G.o t (w + cubeVec v)) (fun v _ => ?_) (fun v _ v' _ hv => ?_)
    fun x hx => ?_
  · refine (mem_tile_chart h _).mpr ⟨w + cubeVec v, rfl, hin v, fun a => ?_⟩
    obtain ⟨k, hk⟩ := hc a
    have h2 : ((v a).val : ℤ) < G.b := by exact_mod_cast (v a).2
    have h3 : (w + cubeVec v) a + t a = (v a).val + G.b * k := by
      change w a + ((v a).val : ℤ) + t a = _; linarith
    rw [h3, hk, Int.add_mul_ediv_left _ _ hb'.ne', Int.mul_ediv_cancel_left _ hb'.ne',
      Int.ediv_eq_zero_of_lt (by positivity) h2, zero_add]
  · have h1 := coordChart_inj G.o (hin v) (hin v') hv
    funext a
    have h2 : w a + ((v a).val : ℤ) = w a + ((v' a).val : ℤ) := congrFun h1 a
    exact Fin.ext (by omega)
  · obtain ⟨u, rfl, hu, hq⟩ := (mem_tile_chart h _).mp hx
    have h1 : ∀ a, 0 ≤ u a - w a ∧ u a - w a < G.b := fun a => by
      have h2 := Int.ediv_mul_cancel (hc a)
      have h3 := Int.emod_add_mul_ediv (u a + t a) G.b
      have h4 := Int.emod_nonneg (u a + t a) hb'.ne'
      have h5 := Int.emod_lt_of_pos (u a + t a) hb'
      rw [hq a, mul_comm, h2] at h3
      constructor <;> linarith
    refine ⟨fun a => ⟨(u a - w a).toNat, by have := h1 a; omega⟩, Finset.mem_univ _, ?_⟩
    congr 1
    funext a
    change w a + (((u a - w a).toNat : ℕ) : ℤ) = u a
    have := h1 a; omega

variable {P : ScaleParams} {H H' : HorizonConfig P} (I : SchedInp P H) (I' : SchedInp P H')

/-- The number of slots of a regular tile. -/
lemma numSlots_regular (s : Fin H.m) (hb : 0 < side H s) {t w : Fin 3 → ℤ} (h : ∀ a, RegAx H.L (side H s) (w a + t a))
    (hc : IsCorner (side H s) t w) :
    (I.cfg s ((I.grid s).tileOf (coordChart (I.o s) t w)) false).numSlots = side H s ^ 3 := by
  have h1 : (I.cfg s ((I.grid s).tileOf (coordChart (I.o s) t w)) false).numSlots =
      ((I.grid s).tile ((I.grid s).tileOf (coordChart (I.o s) t w))).card := SiteOrd.length_siteOrder _
  rw [h1]
  exact card_tile_regular (G := I.grid s) hb h hc

/-! ## 2. Matching samples -/

/-- **Two samples seen from two roots agree in a window.** -/
structure SampleMatch (t t' z₀ : Fin 3 → ℤ) (N J : ℕ) (ω : FullOmega H.L H.m (PrivIx I) (PrivV I))
    (ω' : FullOmega H'.L H'.m (PrivIx I') (PrivV I')) : Prop where
  sign : ∀ z, dZ z₀ z ≤ N → ω (.inl (coordChart (I.o 0) t z)) = ω' (.inl (coordChart (I'.o 0) t' z))
  flip : ∀ z, dZ z₀ z ≤ N → ∀ (n : Fin (H.m - 1)) (n' : Fin (H'.m - 1)), n.val = n'.val →
    ω (.inr (.inl (coordChart (I.o 0) t z, n))) = ω' (.inr (.inl (coordChart (I'.o 0) t' z, n')))
  seed : ∀ w, dZ z₀ w ≤ N → ∀ (s : Fin H.m) (s' : Fin H'.m), s.val = s'.val → s.val < J → IsCorner (side H s) t w →
    ∀ (j : Fin (I.cfg s ((I.grid s).tileOf (coordChart (I.o s) t w)) false).numSlots)
      (j' : Fin (I'.cfg s' ((I'.grid s').tileOf (coordChart (I'.o s') t' w)) false).numSlots), j.val = j'.val →
    (ω (.inr (.inr ⟨s, (I.grid s).tileOf (coordChart (I.o s) t w), j⟩))).val =
      (ω' (.inr (.inr ⟨s', (I'.grid s').tileOf (coordChart (I'.o s') t' w), j'⟩))).val

variable {I I'}

lemma finU_val_congr {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (h : n = n') (u : ℝ) :
    (finU hn u).val = (finU hn' u).val := by subst h; rfl

/-- **Equal means.**  The roots `t`, `t'` have the same position in the grids of the stages before `J`; the tori
may be different.  Outputs which agree for matching samples have equal means. -/
theorem mean_eq_of_sampleMatch {t t' z₀ : Fin 3 → ℤ} {N J : ℕ} (hw : WindowOK H t z₀ N J) (hw' : WindowOK H' t' z₀ N J)
    (hpos : ∀ s < J, 0 < side H s) (hside : ∀ s < J, side H s = side H' s)
    (hres : ∀ s < J, ∀ a, (side H s : ℤ) ∣ t' a - t a)
    {g : FullOmega H.L H.m (PrivIx I) (PrivV I) → ℝ} {g' : FullOmega H'.L H'.m (PrivIx I') (PrivV I') → ℝ}
    (hg : ∀ ω ω', SampleMatch I I' t t' z₀ N J ω ω' → g ω = g' ω') :
    ∑ ω, (sampleLaw I).prob ω * g ω = ∑ ω, (sampleLaw I').prob ω * g' ω := by
  obtain ⟨Φ, h1, -, h3⟩ := exists_couple_window (I := I) hw
  obtain ⟨Φ', h1', -, h3'⟩ := exists_couple_window (I := I') hw'
  rw [← h1, ← h1']
  congr 1
  funext U
  refine hg _ _ ⟨fun z hz => ?_, fun z hz n n' hn => ?_, fun w hz s s' hs hsJ hc j j' hj => ?_⟩
  · rw [h3 U (.inl z) hz _ rfl, h3' U (.inl z) hz _ rfl]; rfl
  · have e : coordOf I t (.inr (.inl (z, n.val))) = some (.inr (.inl (coordChart (I.o 0) t z, n))) :=
      dite_eq_left n.2
    have e' : coordOf I' t' (.inr (.inl (z, n.val))) = some (.inr (.inl (coordChart (I'.o 0) t' z, n'))) := by
      obtain ⟨n', h⟩ := n'
      obtain rfl : n.val = n' := hn
      exact dite_eq_left h
    rw [h3 U _ (show _ ∈ window z₀ N J from hz) _ e, h3' U _ (show _ ∈ window z₀ N J from hz) _ e']
    change decide _ = decide _
    rw [hn]
  · obtain ⟨s, hsm⟩ := s
    obtain ⟨s', hsm'⟩ := s'
    obtain rfl : s = s' := hs
    obtain ⟨j, hj1⟩ := j
    obtain ⟨j', hj1'⟩ := j'
    obtain rfl : j = j' := hj
    have hc' : IsCorner (side H' s) t' w := fun a => by
      rw [← hside s hsJ]
      have := dvd_add (hc a) (hres s hsJ a)
      rwa [show w a + t a + (t' a - t a) = w a + t' a by ring] at this
    have e : coordOf I t (.inr (.inr (s, w, j))) = some (.inr (.inr
        ⟨⟨s, hsm⟩, (I.grid ⟨s, hsm⟩).tileOf (coordChart (I.o s) t w), ⟨j, hj1⟩⟩)) :=
      dite_eq_left ⟨hsm, hj1, hc⟩
    have e' : coordOf I' t' (.inr (.inr (s, w, j))) = some (.inr (.inr
        ⟨⟨s, hsm'⟩, (I'.grid ⟨s, hsm'⟩).tileOf (coordChart (I'.o s) t' w), ⟨j, hj1'⟩⟩)) :=
      dite_eq_left ⟨hsm', hj1', hc'⟩
    have hk : (.inr (.inr (s, w, j)) : UIdx) ∈ window z₀ N J := ⟨hsJ, hz⟩
    rw [h3 U _ hk _ e, h3' U _ hk _ e']
    have h4 := numSlots_regular I ⟨s, hsm⟩ (hpos s hsJ) (hw.2 s hsJ w hz) hc
    have h5 := numSlots_regular I' ⟨s, hsm'⟩ (by rw [← hside s hsJ]; exact hpos s hsJ) (hw'.2 s hsJ w hz) hc'
    have h6 : side H s ^ 3 = side H' s ^ 3 := by rw [hside s hsJ]
    exact finU_val_congr (letters_pos ⟨j, hj1⟩) (letters_pos ⟨j, hj1'⟩)
      (congrArg (fun k => 2 * (k - j)) (h4.trans (h6.trans h5.symm))) _

/-! ## 3. Finite range -/

/-- A coordinate of the sample within `N` of `x`, at a stage before `J`. -/
def Near (I : SchedInp P H) (N J : ℕ) (x : Torus3D H.L) : FullCoord H.L H.m (PrivIx I) → Prop
  | .inl y => ResetGeom.torusLinfDist H.L x y ≤ N
  | .inr (.inl (y, _)) => ResetGeom.torusLinfDist H.L x y ≤ N
  | .inr (.inr c) => c.1.val < J ∧ ∃ y ∈ (I.grid c.1).tile c.2.1, ResetGeom.torusLinfDist H.L x y ≤ N

/-- The output reads only coordinates within `N`. -/
def ReadsNear (I : SchedInp P H) (N J : ℕ) (x : Torus3D H.L)
    (g : FullOmega H.L H.m (PrivIx I) (PrivV I) → ℝ) : Prop :=
  ∀ ω ω', (∀ i, Near I N J x i → ω i = ω' i) → g ω = g ω'

/-- **Outputs at far sites are uncorrelated.** -/
theorem prob_mul_of_near {N J B : ℕ} (hB : ∀ s : Fin H.m, s.val < J → side H s ≤ B) {x y : Torus3D H.L}
    (hxy : 2 * N + 2 * B < ResetGeom.torusLinfDist H.L x y) {g g' : FullOmega H.L H.m (PrivIx I) (PrivV I) → ℝ}
    (hg : ReadsNear I N J x g) (hg' : ReadsNear I N J y g') :
    ∑ ω, (sampleLaw I).prob ω * (g ω * g' ω) =
      (∑ ω, (sampleLaw I).prob ω * g ω) * ∑ ω, (sampleLaw I).prob ω * g' ω := by
  classical
  have tri : ∀ z, ResetGeom.torusLinfDist H.L x z ≤ N → ResetGeom.torusLinfDist H.L y z ≤ N → False := fun z h1 h2 => by
    have h3 := OrdinaryTile.torusLinfDist_triangle H.L x z y
    rw [OrdinaryTile.torusLinfDist_symm H.L z y] at h3
    omega
  refine prob_mul_of_disjoint (sampleLaw I) (A := Finset.univ.filter (Near I N J x))
    (B := Finset.univ.filter (Near I N J y)) ?_
    (fun ω ω' h => hg ω ω' fun i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    fun ω ω' h => hg' ω ω' fun i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  rw [Finset.disjoint_filter]
  rintro (z | ⟨z, n⟩ | c) - h1 h2
  · exact tri z h1 h2
  · exact tri z h1 h2
  · obtain ⟨hJ, u, hu, h1'⟩ := h1
    obtain ⟨-, v, hv, h2'⟩ := h2
    have h3 := OrdinaryTile.torusLinfDist_triangle H.L x u y
    have h4 := OrdinaryTile.torusLinfDist_triangle H.L u v y
    rw [OrdinaryTile.torusLinfDist_symm H.L v y] at h4
    have h5 := (I.grid c.1).enl_sub_ball (r := 0) hu (mem_enl.2 ⟨v, hv, by
      rw [show ResetGeom.torusLinfDist H.L v v = 0 by simp [ResetGeom.torusLinfDist, ResetGeom.zmodDist]]⟩)
    have h6 : (I.grid c.1).b ≤ B := hB c.1 hJ
    omega

/-! ## 4. The run gives local fields -/

/-- The root which represents a residue class, away from the seam. -/
def repr0 (p N : ℕ) (o : Fin 3 → ZMod p) : Fin 3 → ℤ := fun a => N + ((o a - (N : ZMod p)).val : ℤ)

lemma repr0_resid {p N : ℕ} [NeZero p] (o : Fin 3 → ZMod p) : resid p (repr0 p N o) = o := by
  funext a
  change (((N : ℤ) + ((o a - (N : ZMod p)).val : ℤ) : ℤ) : ZMod p) = o a
  push_cast
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

variable {ι Ω : Type*} [MeasurableSpace Ω] {l : Filter ι} {Pr : Measure Ω}
  {Pn : ι → ScaleParams} {Hn : ∀ n, HorizonConfig (Pn n)} {In : ∀ n, SchedInp (Pn n) (Hn n)}

/-- **A quantity of the run is a local field.**  `pr n` is the sample of horizon `n` on one probability space; the
parameters `Pn n`, in particular the step `q`, may change with `n`.  The
sides of the stages before `J` have the values `b s`; `p` is a multiple of `8 b s`.  The quantity `g n` at `x`
reads only coordinates within `N` of `x` (`hnear`) and takes equal values for matching samples at roots with the
same residue away from a seam of width `K` (`hcov`).  Its means at the finitely many representative roots
converge (`hlim`).  Then it is a local field with the average of the limits as mean value. -/
theorem localField_of_run {pr : ∀ n, Ω → FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n))}
    (hpm : ∀ n, ∀ h : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ, Measurable fun ω => h (pr n ω))
    (hpr : ∀ n, ∀ h : FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → ℝ,
      ∫ ω, h (pr n ω) ∂Pr = ∑ w, (sampleLaw (In n)).prob w * h w)
    (hL : Tendsto (fun n => (Hn n).L) l atTop) {b : ℕ → ℕ} {p N K J B : ℕ} (hp : 0 < p) (hJ : 0 < J)
    (hb : ∀ s < J, 0 < b s ∧ b s ≤ B ∧ 8 * b s ∣ p) (hside : ∀ᶠ n in l, ∀ s < J, side (Hn n) s = b s)
    {g : ∀ n, FullOmega (Hn n).L (Hn n).m (PrivIx (In n)) (PrivV (In n)) → Torus3D (Hn n).L → ℝ} {M : ℝ}
    (hM : ∀ n ω x, |g n ω x| ≤ M) (hnear : ∀ᶠ n in l, ∀ x, ReadsNear (In n) N J x fun ω => g n ω x)
    (hcov : ∀ᶠ n in l, ∀ t t' : Fin 3 → ℤ, (∀ a, (p : ℤ) ∣ t' a - t a) →
      (∀ a, (K : ℤ) ≤ t a ∧ t a + K ≤ (Hn n).L) → (∀ a, (K : ℤ) ≤ t' a ∧ t' a + K ≤ (Hn n).L) →
      ∀ ω ω', SampleMatch (In n) (In n) t t' 0 K J ω ω' →
        g n ω (projTorus (Hn n).L t) = g n ω' (projTorus (Hn n).L t'))
    {a₀ : (Fin 3 → ZMod p) → ℝ}
    (hlim : ∀ o, Tendsto (fun n => ∑ w, (sampleLaw (In n)).prob w *
      g n w (projTorus (Hn n).L (repr0 p (K + 9 * B) o))) l (𝓝 (a₀ o))) :
    LocalField l Pr (fun n => (Hn n).L) (fun n ω => g n (pr n ω)) M (((p : ℝ) ^ 3)⁻¹ * ∑' o, a₀ o) := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨fun n x => hpm n fun w => g n w x, fun n ω x => hM n _ x, p, K + 9 * B, 2 * N + 2 * B,
    fun n o => ∑ w, (sampleLaw (In n)).prob w * g n w (projTorus (Hn n).L (repr0 p (K + 9 * B) o)), hp, ?_, ?_⟩
  · simp only [tsum_fintype]
    exact (tendsto_finsetSum _ fun o _ => hlim o).const_mul _
  filter_upwards [hside, hnear, hcov, hL.eventually_ge_atTop (2 * (K + 9 * B) + p)] with n hs hn hc hLn
  -- windows of roots away from the seam
  have hwin : ∀ t : Fin 3 → ℤ, (∀ a, ((K + 9 * B : ℕ) : ℤ) ≤ t a ∧ t a + (K + 9 * B : ℕ) ≤ (Hn n).L) →
      WindowOK (Hn n) t 0 K J := fun t ht => ⟨hJ, fun s hsJ w hw a => by
    have h1 := dZ_le.mp hw a
    have h2 := ht a
    have h3 := (hb s hsJ).2.1
    rw [hs s hsJ]
    have h4 : (0 - w a).natAbs ≤ K := h1
    refine regAx_of_lt (hb s hsJ).1 ?_ ?_ <;> push_cast at h2 ⊢ <;> omega⟩
  refine ⟨fun z hz => ?_, fun x y hxy => ?_⟩
  · rw [hpr n fun w => g n w (projTorus (Hn n).L z)]
    have ht : ∀ a, ((K + 9 * B : ℕ) : ℤ) ≤ repr0 p (K + 9 * B) (resid p z) a ∧
        repr0 p (K + 9 * B) (resid p z) a + (K + 9 * B : ℕ) ≤ (Hn n).L := fun a => by
      have h1 := ZMod.val_lt (resid p z a - ((K + 9 * B : ℕ) : ZMod p))
      unfold repr0
      omega
    have hd : ∀ a, (p : ℤ) ∣ repr0 p (K + 9 * B) (resid p z) a - z a := fun a => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact congrFun (repr0_resid (resid p z)) a
    refine mean_eq_of_sampleMatch (hwin z hz) (hwin _ ht) (fun s hsJ => by rw [hs s hsJ]; exact (hb s hsJ).1)
      (fun _ _ => rfl) (fun s hsJ a => ?_) (hc z _ hd (fun a => ?_) fun a => ?_)
    · rw [hs s hsJ]
      refine dvd_trans ?_ (hd a)
      exact_mod_cast (Dvd.intro_left 8 rfl).trans (hb s hsJ).2.2
    · have := hz a; push_cast at this; omega
    · have := ht a; push_cast at this ⊢; omega
  · rw [hpr n fun w => g n w x * g n w y, hpr n fun w => g n w x, hpr n fun w => g n w y]
    exact prob_mul_of_near (fun s hsJ => by rw [hs s hsJ]; exact (hb s hsJ).2.1) hxy (hn x) (hn y)

end

end Anderson3D.PrefixTree
