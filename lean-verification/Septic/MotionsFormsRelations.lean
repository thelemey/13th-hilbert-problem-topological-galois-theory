import Septic.MotionsFormsClosed
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Записка 61. §6. Целый однородный идеал соотношений и конечный выбор его однородных образующих. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    {H : J → MvPolynomial I k} {d : J → ℕ} {P : MvPolynomial I k}

omit [Fintype I] [Fintype J] in
theorem forms_component {a : ℕ} (ha : 0 < a) (hh : ∀ j, (H j).IsHomogeneous a)
    (Q : MvPolynomial J k) {m : ℕ} (hm : m ∈ range (Q.totalDegree + 1)) :
    homogeneousComponent (a*m) (aeval H Q) = aeval H (homogeneousComponent m Q) := by
  conv_lhs => rw [← sum_homogeneousComponent Q,map_sum,map_sum]
  rw [sum_eq_single_of_mem m hm]
  · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous m Q).aeval H hh),
      if_pos rfl]
  intro l _ hl
  have he : a*m ≠ a*l := fun h => hl (Nat.eq_of_mul_eq_mul_left ha h.symm)
  rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous l Q).aeval H hh),
    if_neg he]

def formRelations (H : J → MvPolynomial I k) : Set (MvPolynomial J k) :=
  {Q | (∃ m, Q.IsHomogeneous m) ∧ aeval H Q = 0}

omit [Fintype I] [Fintype J] in
theorem span_form_relations {a : ℕ} (ha : 0 < a) (hh : ∀ j, (H j).IsHomogeneous a) :
    Ideal.span (formRelations H) = RingHom.ker (aeval (R:=k) H) := by
  apply le_antisymm (Ideal.span_le.mpr fun _ h => RingHom.mem_ker.mpr h.2)
  intro Q hQ
  rw [← sum_homogeneousComponent Q]
  apply Ideal.sum_mem
  intro m hm
  apply Ideal.subset_span
  refine ⟨⟨m,homogeneousComponent_isHomogeneous m Q⟩,?_⟩
  rw [← forms_component ha hh Q hm,RingHom.mem_ker.mp hQ,map_zero]

omit [Fintype I] in
theorem finite_relations {a : ℕ} (ha : 0 < a) (hh : ∀ j, (H j).IsHomogeneous a) :
    ∃ B : Finset (MvPolynomial J k), (↑B : Set _) ⊆ formRelations H ∧
      Ideal.span (↑B : Set _) = RingHom.ker (aeval (R:=k) H) := by
  obtain ⟨B,hB,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=MvPolynomial J k) (formRelations H)).mp
    (IsNoetherian.noetherian _)
  exact ⟨B,hB,h.symm.trans (span_form_relations ha hh)⟩

end Septic.Motions
