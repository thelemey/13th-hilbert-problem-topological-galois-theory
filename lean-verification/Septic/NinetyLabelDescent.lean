import Septic.NinetyLabelAction
import Septic.DiagonalField

/-! Записка 52. Спуск общего сечения к полю неподвижных элементов с сохранением разметки. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {l : k} {y : N} {w : Label → N}
variable {E : Type} [Field E] [Algebra E P] [Algebra E N] [IsScalarTower E P N]
    (α : A7 ≃* (P ≃ₐ[E] P))

theorem LabelSection.over_base (h : LabelSection τ l y w)
    (ht : ∀ g a, τ g a = α g a) :
    ∃ γ : A7 →* (N ≃ₐ[E] N), (∀ g a, γ g (algebraMap P N a) = algebraMap P N (α g a)) ∧
      ∀ g i, γ g (w i) = w (g • i) := by
  have hi : Function.Injective τ := by
    intro g d hgd
    apply α.injective
    apply AlgEquiv.ext
    intro x
    rw [← ht,← ht,hgd]
  obtain ⟨μ,_,hp,hw⟩ := h.action hi
  have hf (g : A7) (a : E) : μ g (algebraMap E N a) = algebraMap E N a := by
    rw [IsScalarTower.algebraMap_apply E P N,hp,ht,(α g).commutes]
  let v (g : A7) : N ≃ₐ[E] N := AlgEquiv.ofRingEquiv (f:=(μ g).toRingEquiv) (hf g)
  have he (g : A7) (x : N) : v g x = μ g x := rfl
  have h₁ : v 1 = 1 := by
    apply AlgEquiv.ext
    intro x
    rw [he,map_one]
    rfl
  have h₂ (g d : A7) : v (g*d) = v g * v d := by
    apply AlgEquiv.ext
    intro x
    rw [AlgEquiv.mul_apply,he,he,he,map_mul,AlgEquiv.mul_apply]
  exact ⟨⟨⟨v,h₁⟩,h₂⟩,fun g a => (hp g a).trans (congrArg (algebraMap P N) (ht g a)),hw⟩

theorem LabelSection.descent [IsGalois E P] (h : LabelSection τ l y w)
    (ht : ∀ g a, τ g a = α g a) :
    ∃ (R : IntermediateField E N) (π : A7 ≃* (N ≃ₐ[R] N)),
      finrank E R = 90 ∧ finrank P N = 90 ∧ MeetInBase E P R N ∧
      adjoin R (Set.range (algebraMap P N)) = ⊤ ∧ IsGalois R N ∧
      (∀ g a, π g (algebraMap P N a) = algebraMap P N (α g a)) ∧
      ∀ g i, π g (w i) = w (g • i) := by
  letI := Finite.of_equiv A7 α.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E P
  letI : FiniteDimensional P N := finite_of_finrank_pos (by rw [h.degree]; decide)
  letI := FiniteDimensional.trans E P N
  obtain ⟨γ,hg,hw⟩ := h.over_base α ht
  obtain ⟨π,hπ⟩ := diagonal_action α γ hg
  exact ⟨_,π,(diagonal_degree α γ hg).trans h.degree,h.degree,diagonal_meet α γ hg,
    diagonal_generate α γ hg,galois_fixed _,fun g a => (hπ g _).trans (hg g a),
    fun g a => (hπ g _).trans (hw g a)⟩

end Septic.Ninety
