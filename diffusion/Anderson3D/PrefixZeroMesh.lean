import Anderson3D.PrefixGreenStart
import Anderson3D.PrefixTreeCells
import Anderson3D.GapLocLayer

/-!
# The energy mesh of stage 0, and the representative energies

* `lev`, `gridCuts`, `sample` : the first dyadic level whose mesh passes the test with the factor `κ`, the mesh of a level, the
  sample energy of the cell of `E`; `meshCuts_eq`, `meshApprox_eq` : the definitions of stage 0 in these terms.
* `gridCuts_subset_dyad`, `sample_mem_dyad`, `sample_mem_Ioo`.
* `stable_lev` : along horizons whose first clock converges to a positive number the level is eventually constant, for all factors
  outside a countable set.
* `repOf_eq_mid` : the representative energy of the run is the midpoint `PrefixTree.mid`, for every energy of the band.
-/

namespace Anderson3D.PrefixZero

open Filter Topology Set
open Anderson3D Anderson3D.PrefixTree Anderson3D.Stage0Discharge Anderson3D.GapLoc
open AndersonTools

open private MeshOK meshLev meshStep meshGridPt meshSteps meshCellSample exists_meshOK from Anderson3D.Stage0Discharge

noncomputable section

/-! ## The mesh of a level -/

/-- Point `j` of the mesh of level `n`. -/
def grid (u v : ℝ) (n j : ℕ) : ℝ := u + (j : ℝ) * ((v - u) / 2 ^ n)

/-- The mesh of level `n`. -/
def gridCuts (u v : ℝ) (n : ℕ) : Finset ℝ := (Finset.range (2 ^ n + 1)).image (grid u v n)

/-- The midpoint of the mesh cell of `E`. -/
def sample (u v : ℝ) (n : ℕ) (E : ℝ) : ℝ := grid u v n (Replay.cutRank (gridCuts u v n) E - 1) + (v - u) / 2 ^ n / 2

/-- The first level which passes the test. -/
def lev (kf : Factor) (u v t : ℝ) : ℕ := leastD fun n => decide (v - u ≤ kf.val * t ^ (5001 : ℕ) * 2 ^ n)

lemma meshLev_eq (kf : Factor) (u v t : ℝ) : meshLev kf u v t = lev kf u v t := by
  classical
  unfold meshLev lev leastD
  by_cases h : ∃ n, MeshOK kf u v t n
  · have h' : ∃ n, decide (v - u ≤ kf.val * t ^ (5001 : ℕ) * 2 ^ n) = true := by
      obtain ⟨n, hn⟩ := h; exact ⟨n, decide_eq_true hn⟩
    rw [dite_eq_left h, dite_eq_left h']
    refine le_antisymm (Nat.find_min' _ ?_) (Nat.find_min' _ ?_)
    · exact of_decide_eq_true (Nat.find_spec h')
    · exact decide_eq_true (Nat.find_spec h)
  · have h' : ¬ ∃ n, decide (v - u ≤ kf.val * t ^ (5001 : ℕ) * 2 ^ n) = true := by
      rintro ⟨n, hn⟩; exact h ⟨n, of_decide_eq_true hn⟩
    rw [dite_eq_right h, dite_eq_right h']

theorem meshCuts_eq (kf : Factor) (u v t : ℝ) : stage0MeshCuts kf u v t = gridCuts u v (lev kf u v t) := by
  rw [← meshLev_eq]; rfl

theorem meshApprox_eq (kf : Factor) (u v t : ℝ) (r0 : ℝ → ℂ) (E : ℝ) :
    stage0MeshApprox kf u v t r0 E = r0 (sample u v (lev kf u v t) E) := by
  rw [← meshLev_eq]; rfl

variable {u v : ℝ}

lemma grid_mem_dyad (n j : ℕ) : grid u v n j ∈ dyad u v := ⟨(j, n), by simp only [grid]; push_cast; ring⟩

theorem gridCuts_subset_dyad (n : ℕ) : (gridCuts u v n : Set ℝ) ⊆ dyad u v := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
  exact grid_mem_dyad n j

theorem sample_mem_dyad (n : ℕ) (E : ℝ) : sample u v n E ∈ dyad u v := by
  have h := half_mem_dyad (grid_mem_dyad (u := u) (v := v) n (Replay.cutRank (gridCuts u v n) E - 1))
    (grid_mem_dyad (u := u) (v := v) n (Replay.cutRank (gridCuts u v n) E - 1 + 1))
  convert h using 1
  unfold sample grid; push_cast; ring

theorem sample_mem_Ioo (n : ℕ) {E : ℝ} (hE : E ∈ Ioo u v) : sample u v n E ∈ Ioo u v := by
  have huv : 0 < v - u := by linarith [hE.1, hE.2]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hs : 0 < (v - u) / 2 ^ n := div_pos huv hp
  have hN : (2 : ℝ) ^ n * ((v - u) / 2 ^ n) = v - u := mul_div_cancel₀ _ hp.ne'
  have hlt : Replay.cutRank (gridCuts u v n) E ≤ 2 ^ n := by
    have hv : v ∈ gridCuts u v n := Finset.mem_image.2 ⟨2 ^ n, by simp, by unfold grid; push_cast; rw [hN]; ring⟩
    have h1 : (gridCuts u v n).filter (· < E) ⊂ gridCuts u v n :=
      Finset.filter_ssubset.2 ⟨v, hv, not_lt.2 hE.2.le⟩
    have h2 : (gridCuts u v n).card ≤ 2 ^ n + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have h3 := Finset.card_lt_card h1
    unfold Replay.cutRank
    omega
  have hpos : 1 ≤ Replay.cutRank (gridCuts u v n) E := by
    refine Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨0, by simp, by simp [grid]⟩, hE.1⟩⟩
  have hc : ((Replay.cutRank (gridCuts u v n) E - 1 : ℕ) : ℝ) + 1 ≤ 2 ^ n := by
    have h1 : Replay.cutRank (gridCuts u v n) E - 1 + 1 ≤ 2 ^ n := by omega
    exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ ((Replay.cutRank (gridCuts u v n) E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hc hs.le
  have h5 := mul_nonneg h0 hs.le
  rw [hN] at h4
  unfold sample grid
  constructor <;> nlinarith

/-! ## The level along the limit -/

section Lim

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ}

/-- A quantity with one limit for all factors. -/
theorem tame_of_lim {α : Type*} [TopologicalSpace α] {F : ℝ → X → α} {y : α} (h : ∀ κ ∈ C, Tendsto (F κ) (l κ) (𝓝 y)) :
    TameOn l C F := ⟨∅, {y}, countable_empty, countable_singleton y, fun κ hκ _ => ⟨y, rfl, h κ hκ⟩⟩

/-- **The level of the mesh is eventually constant.** -/
theorem stable_lev [∀ κ, NeBot (l κ)] (hC : C ⊆ Ioi 0) {kf : ℝ → X → Factor} (hk : ∀ κ ∈ C, ∀ᶠ x in l κ, (kf κ x).val = κ)
    {t : ℝ → X → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ht : ∀ κ ∈ C, Tendsto (t κ) (l κ) (𝓝 t₀)) (huv : u < v) :
    StableOn l C fun κ x => lev (kf κ x) u v (t κ x) := by
  have hv : ∀ n : ℕ, ∀ κ ∈ C, Tendsto (fun x => t κ x ^ (5001 : ℕ) * 2 ^ n) (l κ) (𝓝 (t₀ ^ (5001 : ℕ) * 2 ^ n)) :=
    fun n κ hκ => ((ht κ hκ).pow _).mul_const _
  have h1 : StableOn l C fun κ x => leastD fun n => decide (v - u ≤ κ * (t κ x ^ (5001 : ℕ) * 2 ^ n)) := by
    refine StableOn.leastD (p := fun n κ x => decide (v - u ≤ κ * (t κ x ^ (5001 : ℕ) * 2 ^ n)))
      (fun n => stableOn_le (u := fun _ _ => v - u) (TameOn.const _) (tame_of_lim (hv n)) fun κ hκ h => ?_) fun κ hκ => ?_
    · exact (sub_pos.2 huv).ne' (tendsto_nhds_unique tendsto_const_nhds h.1)
    · have h0 : 0 < κ * t₀ ^ (5001 : ℕ) := mul_pos (hC hκ) (pow_pos ht₀ _)
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((v - u) / (κ * t₀ ^ (5001 : ℕ))) (one_lt_two : (1 : ℝ) < 2)
      rw [div_lt_iff₀ h0] at hn
      refine ⟨n, ?_⟩
      have h2 : v - u < κ * (t₀ ^ (5001 : ℕ) * 2 ^ n) := by linarith
      exact (((hv n κ hκ).const_mul κ).eventually_const_lt h2).mono fun x hx => decide_eq_true hx.le
  refine h1.congr fun κ hκ => (hk κ hκ).mono fun x hx => ?_
  simp only [lev, hx, mul_assoc]

end Lim

/-! ## Representative energies -/

lemma cellLo_lt {F : Finset ℝ} {E : ℝ} (hE : u < E) : u ≤ cellLo u F E ∧ cellLo u F E < E := by
  refine ⟨Finset.le_max' _ _ (Finset.mem_insert_self _ _), (Finset.max'_lt_iff _ _).2 fun c hc => ?_⟩
  rcases Finset.mem_insert.1 hc with rfl | h
  · exact hE
  · exact (Finset.mem_filter.1 h).2

lemma le_cellHi {F : Finset ℝ} {E : ℝ} (hE : E < v) : E ≤ cellHi v F E ∧ cellHi v F E ≤ v := by
  refine ⟨(Finset.le_min'_iff _ _).2 fun c hc => ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩
  rcases Finset.mem_insert.1 hc with rfl | h
  · exact hE.le
  · exact (Finset.mem_filter.1 h).2

/-- The midpoint lies in the band, also if the energy is a cut. -/
theorem mid_mem_Ioo {F : Finset ℝ} {E : ℝ} (hE : E ∈ Ioo u v) : mid u v F E ∈ Ioo u v := by
  obtain ⟨h1, h2⟩ := cellLo_lt (F := F) hE.1
  obtain ⟨h3, h4⟩ := le_cellHi (F := F) hE.2
  unfold mid
  constructor <;> linarith [hE.1, hE.2]

/-- **The representative energy of the run is the midpoint of the cell.** -/
theorem repOf_eq_mid (F : Finset ℝ) {E : ℝ} (hE : E ∈ Ioo u v) : repOf u v (cellOf F E) = mid u v F E := by
  obtain ⟨h1, h2⟩ := cellLo_lt (F := F) hE.1
  obtain ⟨h3, h4⟩ := le_cellHi (F := F) hE.2
  have hlh : cellLo u F E < cellHi v F E := h2.trans_le h3
  have hsub : Ioo (cellLo u F E) (cellHi v F E) ⊆ cellOf F E ∩ Ioo u v := by
    refine fun e he => ⟨fun c hc => ⟨fun h => ?_, fun h => ?_⟩, h1.trans_lt he.1, he.2.trans_le h4⟩
    · exact (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, h⟩))).trans_lt he.1
    · by_contra h'
      exact absurd (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc, not_lt.1 h'⟩)))
        (not_le.2 (h.trans he.2))
  have hsup : cellOf F E ∩ Ioo u v ⊆ Icc (cellLo u F E) (cellHi v F E) := by
    rintro e ⟨he, heu⟩
    constructor
    · refine (Finset.max'_le_iff _ _).2 fun c hc => ?_
      rcases Finset.mem_insert.1 hc with rfl | h
      · exact heu.1.le
      · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h
        exact ((he c h5).1 h6).le
    · refine (Finset.le_min'_iff _ _).2 fun c hc => ?_
      rcases Finset.mem_insert.1 hc with rfl | h
      · exact heu.2.le
      · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h
        exact not_lt.1 fun h7 => absurd ((he c h5).2 h7) (not_lt.2 h6)
  have hne : (Ioo (cellLo u F E) (cellHi v F E)).Nonempty := nonempty_Ioo.2 hlh
  have hinf : sInf (cellOf F E ∩ Ioo u v) = cellLo u F E := by
    refine le_antisymm ?_ (le_csInf (hne.mono hsub) fun e he => (hsup he).1)
    exact (csInf_le_csInf ⟨u, fun x hx => hx.2.1.le⟩ hne hsub).trans_eq (csInf_Ioo hlh)
  have hsupr : sSup (cellOf F E ∩ Ioo u v) = cellHi v F E := by
    refine le_antisymm (csSup_le (hne.mono hsub) fun e he => (hsup he).2) ?_
    exact (csSup_Ioo hlh).symm.trans_le (csSup_le_csSup ⟨v, fun x hx => hx.2.2.le⟩ hne hsub)
  unfold repOf MidRep.midRep mid
  rw [hinf, hsupr]

end

end Anderson3D.PrefixZero
