import Septic.DiagonalModel

/-! Записка 42, §4. Существование поля диагонали внутри
алгебраического замыкания M при заданной башне констант C ⊂ K ⊂ D. -/
namespace Septic
open Module IntermediateField
open scoped TensorProduct

variable {C M D : Type} [Field C] [Field M] [Field D] [Algebra C M] [Algebra C D]
    [CharZero C]

theorem tensor_model (hc : algebraicClosure C M = ⊥)
    (D : Type) [Field D] [Algebra C D] [Algebra.IsAlgebraic C D] :
    ∃ T : IntermediateField M (AlgebraicClosure M), Nonempty (M ⊗[C] D ≃ₐ[M] T) := by
  classical
  letI : Field (M ⊗[C] D) := (regular_tensor_field hc D).toField
  let f : D →ₐ[C] AlgebraicClosure M := IsAlgClosed.lift
  let v := tensorEval M f
  exact ⟨v.fieldRange,⟨AlgEquiv.ofInjectiveField v⟩⟩

variable {E K : Type} [Field E] [Field K] [Algebra C E] [Algebra E M]
    [IsScalarTower C E M] [Algebra C K] [Algebra K D] [IsScalarTower C K D]
    [FiniteDimensional C K] [FiniteDimensional K D] [IsGalois K D]
    [IsGalois E M] [FiniteDimensional E M]

theorem diagonal_existence (hc : algebraicClosure C M = ⊥)
    (α : A7 ≃* (M ≃ₐ[E] M)) (β : A7 ≃* (D ≃ₐ[K] D)) :
    ∃ (T : IntermediateField M (AlgebraicClosure M)) (R : IntermediateField E T),
      FiniteDimensional E T ∧ finrank E R = 2520 * finrank C K ∧
      MeetInBase E M R T ∧ adjoin R (Set.range (algebraMap M T)) = ⊤ ∧
      IsGalois R T ∧ Nonempty (A7 ≃* (T ≃ₐ[R] T)) ∧ ∃ z : T, z ∉ R ∧ IsAlgebraic C z := by
  letI := FiniteDimensional.trans C K D
  obtain ⟨T,⟨e⟩⟩ := tensor_model hc D
  letI : FiniteDimensional M T := finite_of_finrank_pos (by rw [tensor_degree e]; exact finrank_pos)
  obtain ⟨t,ht,_⟩ := restrict_constants (C := C) β
  obtain ⟨R,hr,hh⟩ := diagonal_model e α t ht
  rw [← finrank_mul_finrank C K D,degree_A7 β,mul_comm] at hr
  exact ⟨T,R,FiniteDimensional.trans E M T,hr,hh⟩

end Septic
