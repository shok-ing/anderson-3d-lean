import Anderson3D.GapAJoinCutoff
import Anderson3D.GapASchedConfig
import Anderson3D.GapALegalFormBox
import Anderson3D.GapTransForm

/-!
# Join, form records 2: the cutoff cube of a scheduled tile (step 4)

`Q_0` of a tile lies in the inner cube of a cube of side `6R`, `R = testR + side`, and this larger cube
lies in the neighbourhood of radius `4R - side ≤ 7 side / 2` of the tile. So the gradient regions of the
tiles overlap at most `schedNc` times.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.GapALegalForm Anderson3D.StageTrans
open Anderson3D.SweepCommit AndersonTools Anderson3D.OrdinaryTile
open Anderson3D.GapA.Sched

noncomputable section

section Geometry

variable {L : ℕ} [NeZero L]

private lemma dist_add_nat (y : ZMod L) {m n : ℕ} (h : m ≤ n) :
    ResetGeom.zmodDist (y + (m : ZMod L)) (y + (n : ZMod L)) ≤ n - m := by
  unfold ResetGeom.zmodDist
  refine (min_le_right _ _).trans ?_
  rw [show y + (n : ZMod L) - (y + (m : ZMod L)) = ((n - m : ℕ) : ZMod L) by
    rw [Nat.cast_sub h]; ring, ZMod.val_natCast]
  exact Nat.mod_le _ _

private lemma eq_of_dist {x z : ZMod L} {r : ℕ} (h : ResetGeom.zmodDist x z ≤ r) :
    ∃ d ≤ r, z = x + (d : ZMod L) ∨ z = x - (d : ZMod L) := by
  unfold ResetGeom.zmodDist at h
  rcases le_total (x - z).val (z - x).val with h1 | h1
  · rw [min_eq_left h1] at h
    exact ⟨_, h, Or.inr (by rw [ZMod.natCast_zmod_val]; ring)⟩
  · rw [min_eq_right h1] at h
    exact ⟨_, h, Or.inl (by rw [ZMod.natCast_zmod_val]; ring)⟩

/-- Corner of the cutoff cube of tile `k`. -/
def boxCorner (G : Grid L) (k : Fin G.nT) (R : ℕ) : Torus3D L := fun a =>
  G.o a + ((((finFunctionFinEquiv.symm k : Fin 3 → Fin G.M) a).val * G.b : ℕ) : ZMod L) - ((2 * R : ℕ) : ZMod L)

private lemma idx_of_mem {G : Grid L} {k : Fin G.nT} {x : Torus3D L} (hx : x ∈ G.tile k) (a : Fin 3) :
    blk L G.b (x a - G.o a).val = ((finFunctionFinEquiv.symm k : Fin 3 → Fin G.M) a).val := by
  have h := G.mem_tile.1 hx
  rw [← h]; unfold Grid.tileOf
  rw [Equiv.symm_apply_apply]; rfl

/-- `Q_0` is in the inner cube. -/
theorem enl_sub_inner (G : Grid L) (k : Fin G.nT) {R : ℕ} (hR : G.b ≤ R) :
    enl (G.tile k) R ⊆ GapCForm.cubeImg L R (boxCorner G k R) := by
  intro z hz
  obtain ⟨x, hx, hd⟩ := mem_enl.1 hz
  have hb := G.hb
  have key : ∀ a : Fin 3, ∃ n : ℕ, R ≤ n ∧ n < 5 * R ∧ boxCorner G k R a + (n : ZMod L) = z a := by
    intro a
    set i := ((finFunctionFinEquiv.symm k : Fin 3 → Fin G.M) a).val with hi
    have h0 := idx_of_mem hx a
    have h1 := blk_lower L G.b (x a - G.o a).val
    have h2 := blk_upper_two hb G.hbL (ZMod.val_lt (x a - G.o a))
    rw [h0, ← hi] at h1 h2
    set v := (x a - G.o a).val with hv
    have hxa : x a = G.o a + (v : ZMod L) := by rw [hv, ZMod.natCast_zmod_val]; ring
    obtain ⟨d, hdr, h | h⟩ := eq_of_dist ((Grid.zmodDist_le_linf x z a).trans hd)
    · refine ⟨2 * R + (v - i * G.b) + d, by omega, by omega, ?_⟩
      rw [h, hxa]; unfold boxCorner
      rw [← hi, Nat.cast_add, Nat.cast_add, Nat.cast_sub h1]; ring
    · refine ⟨2 * R + (v - i * G.b) - d, by omega, by omega, ?_⟩
      rw [h, hxa]; unfold boxCorner
      rw [← hi, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub h1]; ring
  choose n h1 h2 h3 using key
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ⟨n a, by have := h2 a; omega⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ⟨h1 a, h2 a⟩⟩, ?_⟩
  funext a; exact h3 a

/-- The larger cube is in a neighbourhood of the tile. -/
theorem outer_sub_enl (G : Grid L) (k : Fin G.nT) {R : ℕ} (hR : G.b ≤ R) :
    outerImg L R (boxCorner G k R) ⊆ enl (G.tile k) (4 * R - G.b) := by
  intro z hz
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hz
  have hb := G.hb
  let i : Fin 3 → Fin G.M := finFunctionFinEquiv.symm k
  let m : Fin 3 → ℕ := fun a => min ((u a).val - 2 * R) (G.b - 1)
  let x : Torus3D L := fun a => G.o a + (((i a).val * G.b + m a : ℕ) : ZMod L)
  have hm : ∀ a, m a < G.b := fun a => lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hx : x ∈ G.tile k := by
    rw [Grid.mem_tile]; unfold Grid.tileOf
    rw [← Equiv.eq_symm_apply]
    funext a
    apply Fin.ext
    change blk L G.b (G.o a + (((i a).val * G.b + m a : ℕ) : ZMod L) - G.o a).val = (i a).val
    have hi : (i a).val < L / G.b := (i a).isLt
    have hma := hm a
    have hlt : (i a).val * G.b + m a < L := by
      have h1 := Nat.mul_le_mul_right G.b (Nat.succ_le_of_lt hi)
      have h2 := Nat.div_mul_le_self L G.b
      rw [Nat.succ_mul] at h1
      omega
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
    unfold blk
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hma]
    omega
  refine mem_enl.2 ⟨x, hx, ?_⟩
  have key : ∀ a : Fin 3, ResetGeom.zmodDist (x a) (embedCube6 L R (boxCorner G k R) u a) ≤ 4 * R - G.b := by
    intro a
    have hu := (u a).isLt
    set c : ZMod L := boxCorner G k R a with hc
    have hxa : x a = c + ((2 * R + m a : ℕ) : ZMod L) := by
      simp only [x, hc, boxCorner, i]; push_cast; ring
    have hza : embedCube6 L R (boxCorner G k R) u a = c + (((u a).val : ℕ) : ZMod L) := rfl
    rw [hxa, hza]
    have hma : m a = min ((u a).val - 2 * R) (G.b - 1) := rfl
    rcases le_total (2 * R + m a) (u a).val with h | h
    · exact (dist_add_nat c h).trans (by omega)
    · rw [ResetGeom.zmodDist_comm]
      exact (dist_add_nat c h).trans (by omega)
  unfold ResetGeom.torusLinfDist
  exact max_le (key 0) (max_le (key 1) (key 2))

end Geometry

/-! ## Step 4: the tile form bound with the local gradient -/

section Tile

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **Step 4, one tile.** A graph Laplacian form which is small in the energy norm with the torus
gradient is small in the energy norm with the gradient on the larger cube. -/
theorem gForm_local {s l : ℕ} (T : TileConfig P H s l) {R : ℕ} (hR : 1 ≤ R) (hL : 6 * R < H.L)
    {x₀ : Torus3D H.L} (hQ : T.Q_0 ⊆ GapCForm.cubeImg H.L R x₀) {w : PortIdx T → PortIdx T → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ g v, |GapAPre.gForm w g| ≤ ε * GapAL.tEnergy T g v)
    (g : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    |GapAPre.gForm w g| ≤ 650 * ε *
      splitE (portSite T) (H.clock 0 * T.t) Finset.univ (outerImg H.L R x₀) g v :=
  local_of_torus (portSite T) (GapAL.tb_pos T) hε hR hL x₀ (fun a => hQ (GapTrans.portSite_Q0 a))
    (GapAPre.gForm w) (fun f c => by unfold GapAPre.gForm; simp only [sub_sub_sub_cancel_right]) h g v

/-- Radius of `Q_0` of a scheduled tile. -/
def boxRad (H : HorizonConfig P) (s B : ℕ) : ℕ := testR H s B + side H s

/-- Gradient region of a scheduled tile. -/
def boxRa (I : SchedInp P H) (s : Fin H.m) (k : Fin (I.grid s).nT) : Finset (Torus3D H.L) :=
  outerImg H.L (boxRad H s.val I.B) (boxCorner (I.grid s) k (boxRad H s.val I.B))

variable (I : SchedInp P H) (s : Fin H.m)

lemma boxRad_lt (ht : H.clock s.val ≤ schedTstar I.B) : 6 * boxRad H s.val I.B < H.L := by
  have h2 := testR_side ht
  have h1 : 6 * boxRad H s.val I.B ≤ 7 * side H s.val := by unfold boxRad; omega
  refine lt_of_le_of_lt h1 ?_
  have t0 := H.clock_pos s.val
  have hB : (0 : ℝ) ≤ (I.B : ℝ) := Nat.cast_nonneg _
  have h3 : 15 * H.clock s.val ≤ 1 := by
    unfold schedTstar at ht
    rw [le_div_iff₀ (by positivity)] at ht
    nlinarith
  have h4 := side_le H s.val
  have h5 : (H.clock s.val) ^ (-6 : ℝ) = H.clock s.val * (H.clock s.val) ^ (-7 : ℝ) := by
    rw [← Real.rpow_one_add' t0.le (by norm_num)]; norm_num
  have h6 : (0 : ℝ) < (H.clock s.val) ^ (-7 : ℝ) := Real.rpow_pos_of_pos t0 _
  have h7 : (H.clock s.val) ^ (-7 : ℝ) ≤ H.L := by
    refine le_trans ?_ H.hL_ge_tm20
    refine (clock_rpow_le H s.val (show (7 : ℝ) ≤ 20 by norm_num)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (sched_clock_anti H s.isLt.le) (by norm_num)
  have h8 : (7 * side H s.val : ℝ) < H.L := by
    rw [h5] at h4
    nlinarith [mul_le_mul_of_nonneg_right h3 h6.le]
  exact_mod_cast h8

/-- **Step 4 for a scheduled tile.** -/
theorem gForm_local_cfg (ht : H.clock s.val ≤ schedTstar I.B) (k : Fin (I.grid s).nT) (aux : Bool)
    {w : PortIdx (I.cfg s k aux) → PortIdx (I.cfg s k aux) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ g v, |GapAPre.gForm w g| ≤ ε * GapAL.tEnergy (I.cfg s k aux) g v)
    (g : PortIdx (I.cfg s k aux) → ℂ) (v : Torus3D H.L → ℂ) :
    |GapAPre.gForm w g| ≤ 650 * ε *
      splitE (portSite (I.cfg s k aux)) (H.clock 0 * H.clock s.val) Finset.univ (boxRa I s k) g v :=
  gForm_local (I.cfg s k aux) (le_trans (side_pos H s.val) (Nat.le_add_left _ _)) (boxRad_lt I s ht)
    (enl_sub_inner (I.grid s) k (Nat.le_add_left _ _)) hε h g v

/-- **Overlap of the gradient regions.** -/
theorem boxRa_overlap (ht : H.clock s.val ≤ schedTstar I.B) (x : Torus3D H.L) :
    (Finset.univ.filter fun k => x ∈ boxRa I s k).card ≤ schedNc := by
  have h2 := testR_side ht
  refine (Finset.card_le_card fun k hk => ?_).trans
    ((I.grid s).enl_overlap (r := 4 * boxRad H s.val I.B - side H s.val) ?_ x)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      outer_sub_enl (I.grid s) k (Nat.le_add_left _ _) (Finset.mem_filter.1 hk).2⟩
  · change _ ≤ 7 * side H s.val
    unfold boxRad; omega

end Tile

end

end Anderson3D.GapAJoin
