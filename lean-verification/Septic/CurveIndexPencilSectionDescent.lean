import Septic.CurveIndexPencilSectionAction

/-! Записка 04. §7. Расширение степени 120 или 144 с сохранением группы Галуа. -/
namespace Septic.CurveIndex
open Ninety IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {j : ℕ} {y : N} {w : Label → N}

variable {E : Type} [Field E] [Algebra E P] [Algebra E N] [IsScalarTower E P N]
    (α : A7 ≃* (P ≃ₐ[E] P))

theorem PencilSection.descent [IsGalois E P] (h : PencilSection τ j y w)
    (ht : ∀ g a, τ g a = α g a) :
    ∃ (R : IntermediateField E N) (π : A7 ≃* (N ≃ₐ[R] N)),
      finrank E R = pencilDegree j ∧ finrank P N = pencilDegree j ∧ MeetInBase E P R N ∧
      adjoin R (Set.range (algebraMap P N)) = ⊤ ∧ IsGalois R N ∧
      (∀ g a, π g (algebraMap P N a) = algebraMap P N (α g a)) ∧
      ∀ g i, π g (w i) = w (g • i) := by
  letI := Finite.of_equiv A7 α.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E P
  letI : FiniteDimensional P N := finite_of_finrank_pos (by rw [h.degree,pencilDegree]; split <;> decide)
  letI := FiniteDimensional.trans E P N
  obtain ⟨γ,hg,hw⟩ := h.over_base α ht
  obtain ⟨π,hπ⟩ := diagonal_action α γ hg
  exact ⟨_,π,(diagonal_degree α γ hg).trans h.degree,h.degree,diagonal_meet α γ hg,
    diagonal_generate α γ hg,galois_fixed _,fun g a => (hπ g _).trans (hg g a),
    fun g a => (hπ g _).trans (hw g a)⟩

end Septic.CurveIndex
