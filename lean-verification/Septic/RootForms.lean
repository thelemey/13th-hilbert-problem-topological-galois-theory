import Septic.AdditiveForm
import Septic.DifferentialCriterion
import Septic.PolynomialCriterion

/-! Записки 39–40. Вложения поля корня для любой выбранной тройки.
На несжимаемом расширении каждая форма образующего ненулевая. -/
namespace Septic
open Module Polynomial IntermediateField
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    {x : Label → M} (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)

include hρ in
theorem triple_embeddings (a : Label) (u : Triple) :
    ∃ σ : Fin 3 → E⟮x a⟯ →ₐ[E] M, ∀ i,
      σ i ⟨x a,mem_adjoin_simple_self E _⟩ = x (u i) := by
  choose g hg using fun i => moveLabel a (u i)
  refine ⟨fun i => (ρ (g i)).toAlgHom.comp E⟮x a⟯.val,fun i => ?_⟩
  exact (hρ (g i) a).trans (congrArg x (hg i))

variable [IsGalois E M] [CharZero M]

include hρ hx in
theorem root_form_nonzero (hn : ¬HasCompression k ρ) (a : Label) (u : Triple)
    (σ : Fin 3 → E⟮x a⟯ →ₐ[E] M)
    (hσ : ∀ i, σ i ⟨x a,mem_adjoin_simple_self E _⟩ = x (u i))
    {y : E⟮x a⟯} (hy : y ∉ (⊥ : IntermediateField E E⟮x a⟯)) :
    orbitForm k σ y ≠ 0 := by
  let pb := IntermediateField.adjoin.powerBasis (IsGalois.integral E (x a))
  obtain ⟨p,hp,he⟩ := pb.exists_eq_aeval y
  have hd : 0 < p.natDegree := by
    by_contra! h
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),aeval_C] at he
    exact hy (mem_bot.mpr ⟨_,he.symm⟩)
  rw [← pb.finrank,degree_seven ρ hρ hx a] at hp
  have hv : (fun i => σ i y) = (fun j => aeval (x j) p) ∘ u := by
    funext i
    rw [he,← aeval_algHom_apply]
    exact congrArg (fun z => aeval z p) (hσ i)
  intro hz
  apply hn
  apply (compression_iff_polynomial ρ hρ hx u).mpr
  refine ⟨p,hd,hp,?_⟩
  rw [← hv,← wedge_zero_iff_dependent]
  exact hz

end Septic
