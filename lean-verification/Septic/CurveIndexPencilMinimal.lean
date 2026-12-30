import Septic.CurveIndexPencilZeros
import Septic.NinetyTransit

/-! Записка 04. §4. Минимальный многочлен одной метки и степень семь. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}

noncomputable def overParameter (k : Type) [Field k] [Algebra k M] (j : ℕ) (s : M) :
    Polynomial k⟮s⟯ := pencil j (⟨s,mem_adjoin_simple_self k s⟩ : k⟮s⟯)

theorem OnPencil.zero (h : OnPencil j s x) : aeval x (overParameter k j s) = 0 := by
  simp only [overParameter,pencil,map_sub,map_mul,map_add,map_pow,map_one,aeval_X,aeval_C]
  exact sub_eq_zero.mpr h

variable [CharZero M] [IsAlgClosed k]

theorem OnPencil.root_degree (h : OnPencil j s x) (hj : 0 < j) (hc : CurveField k M)
    (hs : Transcendental k s) : 7 ≤ finrank k⟮s⟯ k⟮s⟯⟮x⟯ := by
  haveI := finite_parameter hc.fg hc.trdeg (h.transcendental hj hs)
  have hl : k⟮s⟯ ≤ k⟮x⟯ := adjoin_simple_le_iff.mpr (h.parameter hj)
  have he : k⟮s⟯⟮x⟯.restrictScalars k = k⟮x⟯ := by
    rw [restrictScalars_adjoin_eq_sup,sup_eq_right.mpr hl]
  have hu : finrank k⟮s⟯⟮x⟯ M = finrank k⟮x⟯ M :=
    congrArg (fun D : IntermediateField k M => finrank D M) he
  have hh := finrank_mul_finrank k⟮s⟯ k⟮s⟯⟮x⟯ M
  rw [hu] at hh
  apply Nat.le_of_mul_le_mul_right _ (finrank_pos (R:=k⟮x⟯) (M:=M))
  exact (h.degree_bound hj hc hs).trans_eq hh.symm

theorem OnPencil.minimal (h : OnPencil j s x) (hj : 0 < j) (hu : j < 7)
    (hc : CurveField k M) (hs : Transcendental k s) :
    overParameter k j s = minpoly k⟮s⟯ x := by
  have hi : IsIntegral k⟮s⟯ x := ⟨overParameter k j s,pencil_monic hu _,h.zero⟩
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (pencil_monic hu _)
  · exact minpoly.dvd _ _ h.zero
  rw [← IntermediateField.adjoin.finrank hi,pencil_degree hu]
  exact h.root_degree hj hc hs

end Septic.CurveIndex
