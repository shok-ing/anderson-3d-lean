import Anderson3D.PrefixCommitCfg
import Anderson3D.GapBIn9

/-!
# Core, box, anchor and order of a clearing step in integer positions

The site at the position `z` is `φ z = coordChart o 0 z`. All sets lie in a cube which is small compared with the torus.

* `chart_d1`, `chart_inj` : in a small cube the chart keeps the `ℓ¹` distance and is injective;
* `pendComp_chart` : the pending component is the image of `coreZ`;
* `cutBox_chart` : the clearing box is the image of `boxZ`;
* `compAnchor_chart` : which position is the anchor (`IsAnc`);
* `key_chart` : the order of the sites is the lexicographic order of the positions.
-/

namespace Anderson3D.PrefixClear

open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.ResetGeom Anderson3D.GapBIn
open Anderson3D.PrefixTree Anderson3D.PrefixCommit

noncomputable section

/-- Positions. -/
abbrev P3 : Type := Fin 3 → ℤ

/-- `ℓ¹` distance of positions. -/
def d1 (u v : P3) : ℕ := ∑ a : Fin 3, (u a - v a).natAbs

/-- Cube of radius `R`. -/
def cube (c : P3) (R : ℕ) : Finset P3 := Fintype.piFinset fun a => Finset.Icc (c a - R) (c a + R)

lemma mem_cube {c z : P3} {R : ℕ} : z ∈ cube c R ↔ dZ c z ≤ R := by
  unfold cube; rw [Fintype.mem_piFinset, dZ_le]
  exact forall_congr' fun a => by rw [Finset.mem_Icc]; omega

lemma cube_mono {c : P3} {R R' : ℕ} (h : R ≤ R') : cube c R ⊆ cube c R' := fun _ hz => mem_cube.2 ((mem_cube.1 hz).trans h)

lemma self_mem_cube (c : P3) (R : ℕ) : c ∈ cube c R := mem_cube.2 (by rw [PrefixTree.dZ_self]; exact Nat.zero_le _)

lemma dZ_le_d1 (u v : P3) : dZ u v ≤ d1 u v :=
  dZ_le.2 fun a => Finset.single_le_sum (f := fun a => (u a - v a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

lemma cube_add {c u v : P3} {R r : ℕ} (hu : u ∈ cube c R) (h : dZ u v ≤ r) : v ∈ cube c (R + r) :=
  mem_cube.2 (dZ_triangle (mem_cube.1 hu) h)

section Chart

variable {L : ℕ} [NeZero L] (o : Torus3D L) {c : P3} {R : ℕ}

omit [NeZero L] in
lemma cube_small (hL : 18 * R < L) : SmallZ L (cube c R) := fun u hu v hv a => by
  have h1 := dZ_le.1 (mem_cube.1 hu) a
  have h2 := dZ_le.1 (mem_cube.1 hv) a
  omega

lemma chart_d1 (hL : 18 * R < L) {u v : P3} (hu : u ∈ cube c R) (hv : v ∈ cube c R) :
    torusL1Dist L (coordChart o 0 u) (coordChart o 0 v) = d1 u v := by
  have h : ∀ a, 2 * (u a - v a).natAbs ≤ L := fun a => by have := cube_small hL u hu v hv a; omega
  unfold torusL1Dist d1
  simp only [chart_dist o h]

lemma chart_inj (hL : 18 * R < L) {u v : P3} (hu : u ∈ cube c R) (hv : v ∈ cube c R) (h : coordChart o 0 u = coordChart o 0 v) : u = v :=
  chart_injOn o (cube_small hL) (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) h

/-- Sites near a chart point are chart points. -/
lemma exists_pos {u : P3} {x : Torus3D L} {r : ℕ} (h : torusL1Dist L (coordChart o 0 u) x ≤ r) : ∃ w, dZ u w ≤ r ∧ x = coordChart o 0 w :=
  (linf_chart_iff o 0 u r x).1 ((SweepReset.torusLinfDist_le_torusL1Dist _ x).trans h)

/-- Membership in an image, inside the cube. -/
lemma mem_image_chart (hL : 18 * R < L) {S : Finset P3} (hS : S ⊆ cube c R) {z : P3} (hz : z ∈ cube c R) :
    coordChart o 0 z ∈ S.image (coordChart o 0) ↔ z ∈ S := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ => chart_inj o hL (hS hu) hz h ▸ hu, fun h => ⟨z, h, rfl⟩⟩

/-! ## 1. The component -/

open Classical in
/-- Connected component of `c` in `S` with steps of length `≤ r`. -/
def coreZ (S : Finset P3) (r : ℕ) (c : P3) : Finset P3 :=
  S.filter fun z => Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ d1 u v ≤ r) c z

lemma coreZ_sub (S : Finset P3) (r : ℕ) (c : P3) : coreZ S r c ⊆ S := fun z hz => by
  classical
  unfold coreZ at hz; exact (Finset.mem_filter.1 hz).1

/-- **The pending component in positions.** -/
theorem pendComp_chart (hL : 18 * R < L) {S : Finset P3} (hS : S ⊆ cube c R) (r : ℕ) {y : P3} (hy : y ∈ cube c R) :
    pendComp (S.image (coordChart o 0)) r (coordChart o 0 y) = (coreZ S r y).image (coordChart o 0) := by
  classical
  have h1 : ∀ z, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ d1 u v ≤ r) y z →
      pendConn (S.image (coordChart o 0)) r (coordChart o 0 y) (coordChart o 0 z) := fun z h => by
    refine Relation.ReflTransGen.lift (coordChart o 0) (fun u v huv => ?_) _ _ h
    exact ⟨Finset.mem_image_of_mem _ huv.1, Finset.mem_image_of_mem _ huv.2.1, by
      rw [chart_d1 o hL (hS huv.1) (hS huv.2.1)]; exact huv.2.2⟩
  have h2 : ∀ x, pendConn (S.image (coordChart o 0)) r (coordChart o 0 y) x →
      ∃ z ∈ cube c R, x = coordChart o 0 z ∧ Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ d1 u v ≤ r) y z := fun x h => by
    induction h with
    | refl => exact ⟨y, hy, rfl, .refl⟩
    | tail _ he ih =>
      obtain ⟨z, hz, rfl, hc⟩ := ih
      obtain ⟨g1, g2, g3⟩ := he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 g2
      have hzS := (mem_image_chart o hL hS hz).1 g1
      rw [chart_d1 o hL hz (hS hv)] at g3
      exact ⟨v, hS hv, rfl, hc.tail ⟨hzS, hv, g3⟩⟩
  ext x
  unfold pendComp coreZ
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨z, hz, rfl, hc⟩ := h2 x h
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(mem_image_chart o hL hS hz).1 hx, hc⟩)
  · intro hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hz, hc⟩ := Finset.mem_filter.1 hz
    exact ⟨Finset.mem_image_of_mem _ hz, h1 z hc⟩

/-! ## 2. The box -/

/-- Paths of length zero are chains of steps which touch the terminal set. -/
lemma zero_path_iff (T : Finset (Torus3D L)) (x y : Torus3D L) :
    (∃ p, IsTorusPathBetween L x y p ∧ collapsedLenNat T p = 0) ↔
      Relation.ReflTransGen (fun u v => torusAdj L u v ∧ (u ∈ T ∨ v ∈ T)) x y := by
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, h4⟩
    induction p generalizing x with
    | nil => exact absurd h1 id
    | cons a p ih =>
      obtain rfl : a = x := by simpa using h2
      cases p with
      | nil =>
        obtain rfl : a = y := by simpa using h3
        exact .refl
      | cons b q =>
        unfold collapsedLenNat at h4
        have h5 : a ∈ T ∨ b ∈ T := by
          by_contra h
          rw [ite_eq_right h] at h4; omega
        refine .head ⟨h1.1, h5⟩ (ih b (by omega) h1.2 rfl (by simpa using h3))
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[y], ⟨trivial, rfl, rfl⟩, rfl⟩
    | head hs _ ih =>
      obtain ⟨p, ⟨h1, h2, h3⟩, h4⟩ := ih
      cases p with
      | nil => exact absurd h1 id
      | cons b q =>
        obtain rfl := Option.some.inj h2
        refine ⟨_ :: _ :: q, ⟨⟨hs.1, h1⟩, rfl, by simpa using h3⟩, ?_⟩
        unfold collapsedLenNat
        rw [ite_eq_left hs.2, h4]

lemma mem_cutBox (hL : 3 ≤ L) (T B : Finset (Torus3D L)) (r : ℕ) (x : Torus3D L) :
    x ∈ clearingCutBox L T B r ↔
      ∃ y, (∃ b ∈ B, torusL1Dist L y b ≤ r) ∧ Relation.ReflTransGen (fun u v => torusAdj L u v ∧ (u ∈ T ∨ v ∈ T)) x y := by
  unfold clearingCutBox zeroClassPad l1Nbhd collapsedDist
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_eq_zero]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [← zero_path_iff]
  constructor
  · intro h
    obtain ⟨p, hp, h1⟩ := exists_path_eq_collapsedDistNat hL T x y
    exact ⟨p, hp, h1.trans h⟩
  · rintro ⟨p, hp, h1⟩
    exact Nat.le_zero.1 (h1 ▸ collapsedDistNat_le_of_path T hp)

open Classical in
/-- The box in positions, for steps inside the window `W`. -/
def boxZ (T B : Finset P3) (r : ℕ) (W : Finset P3) : Finset P3 :=
  W.filter fun z => ∃ y ∈ W, (∃ b ∈ B, d1 y b ≤ r) ∧
    Relation.ReflTransGen (fun u v => u ∈ W ∧ v ∈ W ∧ d1 u v = 1 ∧ (u ∈ T ∨ v ∈ T)) z y

/-- **The clearing box in positions.** -/
theorem cutBox_chart (hL3 : 3 ≤ L) {r : ℕ} (hL : 18 * (R + r + 1) < L) {T B : Finset P3} (hT : T ⊆ cube c R) (hB : B ⊆ cube c R) :
    clearingCutBox L (T.image (coordChart o 0)) (B.image (coordChart o 0)) r =
      (boxZ T B r (cube c (R + r + 1))).image (coordChart o 0) := by
  classical
  have hT' : T ⊆ cube c (R + r + 1) := hT.trans (cube_mono (by omega))
  have hBW : B ⊆ cube c (R + r + 1) := hB.trans (cube_mono (by omega))
  ext x
  rw [mem_cutBox hL3, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨b', hb', hyb⟩, hxy⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    rw [torusL1Dist_comm] at hyb
    obtain ⟨w, hw, rfl⟩ := exists_pos o hyb
    have hwW : w ∈ cube c (R + r + 1) := cube_mono (by omega) (cube_add (hB hb) hw)
    rw [torusL1Dist_comm, chart_d1 o hL hwW (hBW hb)] at hyb
    have key : ∃ z ∈ cube c (R + r + 1), x = coordChart o 0 z ∧
        Relation.ReflTransGen (fun u v => u ∈ cube c (R + r + 1) ∧ v ∈ cube c (R + r + 1) ∧ d1 u v = 1 ∧ (u ∈ T ∨ v ∈ T)) z w := by
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨w, hwW, rfl, .refl⟩
      | @head a _ hs _ ih =>
        obtain ⟨v, hv, rfl, hc⟩ := ih
        obtain ⟨g1, g2⟩ := hs
        unfold torusAdj at g1
        rw [mem_image_chart o hL hT' hv] at g2
        have hu : ∃ u ∈ cube c (R + r + 1), a = coordChart o 0 u := by
          rcases g2 with g | g
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 g
            exact ⟨u, hT' hu, rfl⟩
          · rw [torusL1Dist_comm] at g1
            obtain ⟨u, hu, rfl⟩ := exists_pos o g1.le
            exact ⟨u, cube_mono (by omega) (cube_add (hT g) hu), rfl⟩
        obtain ⟨u, hu, rfl⟩ := hu
        rw [mem_image_chart o hL hT' hu] at g2
        rw [chart_d1 o hL hu hv] at g1
        exact ⟨u, hu, rfl, hc.head ⟨hu, hv, g1, g2⟩⟩
    obtain ⟨z, hz, rfl, hc⟩ := key
    exact ⟨z, Finset.mem_filter.2 ⟨hz, w, hwW, ⟨b, hb, hyb⟩, hc⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨-, w, hw, ⟨b, hb, hwb⟩, hc⟩ := Finset.mem_filter.1 hz
    refine ⟨coordChart o 0 w, ⟨_, Finset.mem_image_of_mem _ hb, by rw [chart_d1 o hL hw (hBW hb)]; exact hwb⟩, ?_⟩
    refine Relation.ReflTransGen.lift (coordChart o 0) (fun u v huv => ⟨?_, ?_⟩) _ _ hc
    · unfold torusAdj; rw [chart_d1 o hL huv.1 huv.2.1]; exact huv.2.2.1
    · exact huv.2.2.2.imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)

/-! ## 3. Anchor and order -/

/-- `c` is the first position of `B`. -/
def IsAnc (B : Finset P3) (c : P3) : Prop := c ∈ B ∧ ∀ b ∈ B, b ≠ c → keyZ c < keyZ b

lemma rep_chart {A : Finset P3} (hA : SmallZ L A) {u v : P3} (hu : u ∈ A) (hv : v ∈ A) (a : Fin 3) :
    Operator.balRep1D L (coordChart o 0 u a - coordChart o 0 v a) = u a - v a := by
  have h2 : coordChart o 0 u a - coordChart o 0 v a = ((u a - v a : ℤ) : ZMod L) := by
    simp only [coordChart, Pi.zero_apply]; push_cast; ring
  rw [h2]; exact balRep_intCast (by have := hA u hu v hv a; omega)

lemma unwrappedLt_chart (hL : 18 * R < L) {u v : P3} (hu : u ∈ cube c R) (hv : v ∈ cube c R) :
    unwrappedLt L (coordChart o 0 u) (coordChart o 0 v) ↔ keyZ u < keyZ v := by
  unfold unwrappedLt relCoord lex3Pos keyZ
  simp only [rep_chart o (cube_small hL) hv hu, Prod.Lex.toLex_lt_toLex]
  omega

lemma diam_chart (hL : 18 * R < L) {B : Finset P3} (hB : B ⊆ cube c R) :
    ∀ x ∈ B.image (coordChart o 0), ∀ y ∈ B.image (coordChart o 0), 3 * torusL1Dist L x y < L := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  have h1 := cube_small hL u (hB hu) v (hB hv)
  rw [chart_d1 o hL (hB hu) (hB hv)]
  unfold d1
  rw [Fin.sum_univ_three]
  have := h1 0; have := h1 1; have := h1 2
  omega

/-- The anchor of a set in the cube. -/
lemma anchor_chart (hL : 18 * R < L) {B : Finset P3} (hB : B ⊆ cube c R) (hne : B.Nonempty) :
    ∃ a, IsAnc B a ∧ unwrappedAnchor (B.image (coordChart o 0)) = coordChart o 0 a := by
  obtain ⟨h1, h2⟩ := unwrappedAnchor_spec _ (hne.image (coordChart o 0)) (diam_chart o hL hB)
  obtain ⟨a, ha, h0⟩ := Finset.mem_image.1 h1
  rw [← h0] at h2
  exact ⟨a, ⟨ha, fun b hb hba => (unwrappedLt_chart o hL (hB ha) (hB hb)).1 (h2 _ (Finset.mem_image_of_mem _ hb) fun h =>
    hba (chart_inj o hL (hB hb) (hB ha) h))⟩, h0.symm⟩

lemma IsAnc.unique {B : Finset P3} {a a' : P3} (h : IsAnc B a) (h' : IsAnc B a') : a = a' := by
  by_contra hne
  exact lt_asymm (h.2 a' h'.1 (Ne.symm hne)) (h'.2 a h.1 hne)

/-- **The anchor in positions.** -/
theorem compAnchor_chart (hL : 18 * R < L) {B : Finset P3} (hB : B ⊆ cube c R) (hne : B.Nonempty) {y : P3} (hy : y ∈ cube c R) :
    coordChart o 0 y = compAnchor (B.image (coordChart o 0)) ↔ IsAnc B y := by
  obtain ⟨a, ha, h1⟩ := anchor_chart o hL hB hne
  have h2 : compAnchor (B.image (coordChart o 0)) = coordChart o 0 a := by
    unfold compAnchor
    rw [h1]; exact ite_eq_left (Finset.mem_image_of_mem _ ha.1)
  rw [h2]
  exact ⟨fun h => chart_inj o hL hy (hB ha.1) h ▸ ha, fun h => by rw [h.unique ha]⟩

/-- **The order of the sites** seen from the anchor. -/
theorem key_chart (hL : 18 * R < L) {B : Finset P3} (hB : B ⊆ cube c R) (hne : B.Nonempty) {u v : P3} (hu : u ∈ cube c R) (hv : v ∈ cube c R) :
    SiteOrd.key (unwrappedAnchor (B.image (coordChart o 0))) (coordChart o 0 u) ≤
      SiteOrd.key (unwrappedAnchor (B.image (coordChart o 0))) (coordChart o 0 v) ↔ keyZ u ≤ keyZ v := by
  obtain ⟨a, ha, h1⟩ := anchor_chart o hL hB hne
  have hkey : ∀ w ∈ cube c R, SiteOrd.key (coordChart o 0 a) (coordChart o 0 w) = keyZ (w - a) := fun w hw => by
    have h2 : ∀ i, Operator.torusRep L (coordChart o 0 w - coordChart o 0 a) i = w i - a i := fun i =>
      rep_chart o (cube_small hL) hw (hB ha.1) i
    unfold SiteOrd.key keyZ
    simp only [h2, Pi.sub_apply]
  rw [h1, hkey u hu, hkey v hv]
  exact keyZ_le_sub _ _ _

end Chart

end

end Anderson3D.PrefixClear
