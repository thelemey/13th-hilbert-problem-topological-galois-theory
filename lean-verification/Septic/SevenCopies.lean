import Septic.RelativeDegree
import Septic.SplitTensor

/-! Записка 39, §§2–3. Тензорная алгебра геометрического общего слоя
конечного накрытия. Изоморфизм сохраняет отображение на базу. -/
namespace Septic
open IntermediateField Module
open scoped TensorProduct IntermediateField

def Copies (C E A K : Type) [Field C] [CommRing E] [CommRing A] [Field K]
    [Algebra C E] [Algebra C A] [Algebra C K] [Algebra E A] (n : ℕ) : Prop :=
  ∃ e : A ⊗[C] K ≃ₐ[C] (Fin n → E ⊗[C] K),
    ∀ a : E, ∀ b : K, e (algebraMap E A a ⊗ₜ[C] b) = fun _ => a ⊗ₜ[C] b

variable {C E M : Type} [Field C] [Field E] [Field M]
    [Algebra C E] [Algebra E M] [Algebra C M] [IsScalarTower C E M]
    [CharZero C] (hc : algebraicClosure C E = ⊥)

include hc in
theorem copies_of_equal_degree {A : Type} [Field A] [Algebra C A] [Algebra E A]
    [IsScalarTower C E A] [FiniteDimensional E A]
    (hd : finrank C (algebraicClosure C A) = finrank E A)
    (K : Type) [Field K] [Algebra C K] [IsAlgClosed K] :
    Copies C E A K (finrank E A) := by
  letI : FiniteDimensional C (algebraicClosure C A) :=
    FiniteDimensional.of_finrank_pos (hd.symm ▸ (finrank_pos (R := E) (M := A)))
  obtain ⟨t⟩ := regular_tensor_equiv hc (algebraicClosure C A).val hd
  exact split_after_descent K hd t

variable [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (A : IntermediateField E M)

include ρ hc in
theorem seven_copies (ha : finrank E A = 7)
    (K : Type) [Field K] [Algebra C K] [IsAlgClosed K] [Algebra.IsAlgebraic C K] :
    IsField (E ⊗[C] K) ∧
    ((¬NewAlgebraic C E M ∧ IsField (A ⊗[C] K)) ∨
      (NewAlgebraic C E M ∧ Copies C E A K 7)) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  refine ⟨regular_tensor_field hc K,?_⟩
  rcases seven_or_one A hc ρ ha with ⟨hn,ht⟩ | ⟨hn,hd⟩
  · exact Or.inl ⟨hn,regular_tensor_field ht K⟩
  · have hh := copies_of_equal_degree hc (hd.trans ha.symm) K
    rw [ha] at hh
    exact Or.inr ⟨hn,hh⟩

end Septic
