import Septic.ProductInside
import Septic.DiagonalField

/-! Записка 42, §3. Пересечение композита MD с F как неподвижное
поле действия, заданного на обоих сомножителях. -/
namespace Septic
open Module IntermediateField
open scoped TensorProduct

variable {C E F M D P : Type} [Field C] [Field E] [Field F] [Field M] [Field D] [Field P]
    [Algebra C E] [Algebra C M] [Algebra C D] [Algebra C P]
    [Algebra E M] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower C E M] [IsScalarTower C M P] [IsScalarTower E M P] [CharZero C]
    [IsGalois E M] [IsGalois F P] [FiniteDimensional E M] [FiniteDimensional F P]
    [FiniteDimensional C D]

theorem diagonal_inside (hc : algebraicClosure C M = ⊥) (j : D →ₐ[C] P)
    (α : (P ≃ₐ[F] P) ≃* (M ≃ₐ[E] M)) (β : (P ≃ₐ[F] P) →* (D ≃ₐ[C] D))
    (ha : ∀ σ a, algebraMap M P (α σ a) = σ (algebraMap M P a))
    (hb : ∀ σ b, j (β σ b) = σ (j b)) :
    ∃ (T : IntermediateField M P) (γ : (P ≃ₐ[F] P) →* (T ≃ₐ[E] T)),
      T = adjoin M (Set.range j) ∧
      (∀ σ z, T.val (γ σ z) = σ (T.val z)) ∧
      (∀ x : T, x ∈ fixedField γ.range ↔ T.val x ∈ Set.range (algebraMap F P)) ∧
      finrank E (fixedField γ.range) = finrank C D ∧
      MeetInBase E M (fixedField γ.range) T ∧
      adjoin (fixedField γ.range) (Set.range (algebraMap M T)) = ⊤ := by
  obtain ⟨T,e,ht,he⟩ := tensor_inside hc j
  letI : FiniteDimensional M T := finite_of_finrank_pos (by rw [tensor_degree e]; exact finrank_pos)
  letI := FiniteDimensional.trans E M T
  obtain ⟨γ,hγ⟩ := tensor_action e α.toMonoidHom β
  have hh (g : P ≃ₐ[F] P) (a : M) : γ g (algebraMap M T a) = algebraMap M T (α g a) := by
    have hu := hγ g a 1
    rw [map_one] at hu
    exact (congrArg (γ g) (e.commutes a).symm).trans (hu.trans (e.commutes (α g a)))
  have hs (σ : P ≃ₐ[F] P) (z : T) : T.val (γ σ z) = σ (T.val z) :=
    tensor_restriction T j e he (α σ) (β σ) (γ σ) σ (ha σ) (hb σ) (hγ σ) z
  refine ⟨T,γ,ht,hs,?_,(diagonal_degree α γ hh).trans (tensor_degree e),
    diagonal_meet α γ hh,diagonal_generate α γ hh⟩
  intro x
  rw [mem_fixedField_iff,IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro hx σ
    rw [← hs,hx (γ σ) ⟨σ,rfl⟩]
  · rintro hx _ ⟨σ,rfl⟩
    exact T.val.injective ((hs σ x).trans (hx σ))

end Septic
