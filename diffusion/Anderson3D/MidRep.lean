import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! The midpoint of a cell as representative energy. -/

namespace Anderson3D.MidRep

/-- Midpoint of `K ∩ (u, v)`. -/
noncomputable def midRep (u v : ℝ) (K : Set ℝ) : ℝ := (sInf (K ∩ Set.Ioo u v) + sSup (K ∩ Set.Ioo u v)) / 2

theorem midRep_spec {u v : ℝ} {K : Set ℝ} (hK : K.OrdConnected)
    (hex : ∃ e, e ∈ K ∧ (∃ e' ∈ K, e < e') ∧ e ∈ Set.Ioo u v) :
    midRep u v K ∈ K ∧ (∃ e' ∈ K, midRep u v K < e') ∧ midRep u v K ∈ Set.Ioo u v := by
  obtain ⟨e, he, ⟨e', he', hlt⟩, heu⟩ := hex
  set I := K ∩ Set.Ioo u v with hI
  have hIo : I.OrdConnected := hK.inter Set.ordConnected_Ioo
  have hbb : BddBelow I := ⟨u, fun x hx => hx.2.1.le⟩
  have hba : BddAbove I := ⟨v, fun x hx => hx.2.2.le⟩
  have h1I : e ∈ I := ⟨he, heu⟩
  have hf : e < min e' ((e + v) / 2) := lt_min hlt (by linarith [heu.2])
  have h2I : min e' ((e + v) / 2) ∈ I :=
    ⟨hK.out he he' ⟨hf.le, min_le_left _ _⟩, heu.1.trans hf, (min_le_right _ _).trans_lt (by linarith [heu.2])⟩
  have hlh : sInf I < sSup I := (csInf_le hbb h1I).trans_lt (hf.trans_le (le_csSup hba h2I))
  have hd : 0 < sSup I - sInf I := sub_pos.2 hlh
  obtain ⟨a, ha, ham⟩ := exists_lt_of_csInf_lt ⟨e, h1I⟩ (show sInf I < midRep u v K by
    unfold midRep; rw [← hI]; linarith)
  obtain ⟨b, hb, hbm⟩ := exists_lt_of_lt_csSup ⟨e, h1I⟩ (show midRep u v K < sSup I by
    unfold midRep; rw [← hI]; linarith)
  have hm := hIo.out ha hb ⟨ham.le, hbm.le⟩
  exact ⟨hm.1, ⟨b, hb.1, hbm⟩, hm.2⟩

end Anderson3D.MidRep
