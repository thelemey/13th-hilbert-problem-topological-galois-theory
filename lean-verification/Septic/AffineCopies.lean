import Septic.Normalize

/-! Записка 39, §§2–3. Семь копий самой нормальной аффинной базы
после расширения констант. Изоморфизм согласован с проекцией. -/
namespace Septic
open IntermediateField Module
open scoped TensorProduct IntermediateField

theorem affine_disconnected_of_copies {C R S : Type}
    [Field C] [CommRing R] [CommRing S] [Algebra C R] [Algebra C S] [Algebra R S]
    [Nontrivial (R ⊗[C] AlgebraicClosure C)]
    (h : Copies C R S (AlgebraicClosure C) 7) : ¬AffineConnected C S := by
  obtain ⟨e,_⟩ := h
  exact disconnected_of_product (by decide : 1 < 7)
    e.symm.toRingEquiv.toRingHom e.symm.injective

variable {C E : Type} [Field C] [Field E] [Algebra C E] [CharZero C]
    (R : Type) [CommRing R] [Algebra C R] [Algebra R E] [IsScalarTower C R E]
    [IsFractionRing R E] [IsIntegrallyClosed R]

theorem normalization_copies {A : Type} [Field A] [Algebra C A] [Algebra E A]
    [Algebra R A] [IsScalarTower C E A] [IsScalarTower R E A] [IsScalarTower C R A]
    [FiniteDimensional E A] (hc : algebraicClosure C E = ⊥)
    (hd : finrank C (algebraicClosure C A) = finrank E A)
    (K : Type) [Field K] [Algebra C K] [IsAlgClosed K] :
    Copies C R (integralClosure R A) K (finrank E A) := by
  letI : FiniteDimensional C (algebraicClosure C A) :=
    FiniteDimensional.of_finrank_pos (hd.symm ▸ (finrank_pos (R := E) (M := A)))
  obtain ⟨t⟩ := regular_tensor_equiv hc (algebraicClosure C A).val hd
  obtain ⟨u⟩ := normalization_equiv R t
  exact split_after_descent K hd u

variable {M : Type} [Field M] [Algebra C M] [Algebra E M] [IsScalarTower C E M]
    [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (A : IntermediateField E M) (ha : finrank E A = 7) (hc : AffineConnected C R)

variable [Algebra R A] [IsScalarTower R E A] [IsScalarTower C R A]

omit [IsScalarTower R E A] in
include ρ ha hc in
theorem affine_disconnected_iff :
    ¬AffineConnected C (integralClosure R A) ↔ NewAlgebraic C E M := by
  rw [normalization_connected C R A]
  exact disconnected_iff_new ρ A ha ((normal_affine_connected C R E).mp hc)

include ρ ha hc in
theorem affine_seven_copies :
    ¬AffineConnected C (integralClosure R A) ↔
      Copies C R (integralClosure R A) (AlgebraicClosure C) 7 := by
  constructor
  · intro hn
    letI := Finite.of_equiv A7 ρ.toEquiv
    letI := IsGalois.finiteDimensional_of_finite E M
    have hg := geomConnected_iff.mp ((normal_affine_connected C R E).mp hc)
    have hd := relative_degree A hg ρ ((affine_disconnected_iff R ρ A ha hc).mp hn)
    have he := normalization_copies (A := A) R hg hd (AlgebraicClosure C)
    rw [ha] at he
    exact he
  · intro hs
    have hg := geomConnected_iff.mp ((normal_affine_connected C R E).mp hc)
    haveI := regular_tensor_domain hg (AlgebraicClosure C)
    letI : IsDomain (R ⊗[C] AlgebraicClosure C) := Function.Injective.isDomain _
      (tensor_injection (IsScalarTower.toAlgHom C R E) (IsFractionRing.injective R E)
        (AlgebraicClosure C))
    exact affine_disconnected_of_copies hs

end Septic
