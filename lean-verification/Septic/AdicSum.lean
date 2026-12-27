import Septic.PrimesAbove

/-! Записки 45–46. Сумма порядков в одном слое над точкой
с алгебраически замкнутым полем вычетов. -/
namespace Septic
open IsDedekindDomain Ideal Finset
open scoped WithZero
attribute [local instance] Ideal.Quotient.field
variable {A M : Type} [CommRing A] [IsDedekindDomain A] [Field M] {x : A}

theorem adic_sum (R K : Type) [CommRing R] [IsDedekindDomain R] [Algebra A R]
    [NoZeroSMulDivisors A R] [Algebra R M] [IsFractionRing R M] [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra K M] [Algebra A M]
    [IsScalarTower A R M] [IsScalarTower A K M] [Module.Finite A R]
    (hx : x ≠ 0) [(span {x}).IsMaximal] [IsAlgClosed (A ⧸ span {x})] :
    ∃ S : Finset (Valuation M ℤᵐ⁰),
      (∀ v, v ∈ S ↔ Function.Surjective v ∧ (∀ a : R, v (algebraMap R M a) ≤ 1) ∧
        v (algebraMap A M x) < 1) ∧
      ∑ v ∈ S, placeOrder v (algebraMap A M x) = (Module.finrank K M : ℤ) := by
  classical
  let T := primesOverFinset (span {x}) R
  let f : ↥T → Valuation M ℤᵐ⁰ := fun P => (overPoint P).valuation M
  refine ⟨T.attach.image f,fun v => ?_,?_⟩
  · rw [IsScalarTower.algebraMap_apply A R M,← over_point_iff hx,mem_image]
    simp only [f,T,mem_attach,true_and]
  · have hp := mt span_singleton_eq_bot.mp hx
    have he := sum_ramification_inertia R K M hp
    rw [sum_image (over_injective (M := M) (R := R) (span {x})).injOn,
      ← he,Nat.cast_sum]
    conv_rhs => rw [← sum_attach]
    apply sum_congr rfl
    intro P _
    rw [trivial_inertia hp P.property,mul_one,IsScalarTower.algebraMap_apply A R M]
    exact adic_ramification (overPoint P)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A R)).mpr hx)

end Septic
