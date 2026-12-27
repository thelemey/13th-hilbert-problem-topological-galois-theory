import Septic.PolynomialParameter
import Septic.IntegralPlace

/-! Записки 45–46. Дивизор нулей непостоянной функции на кривой
над алгебраически замкнутым полем имеет степень [M : F(x)]. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M] {x : M}

attribute [local instance] Ideal.Quotient.field

theorem finite_parameter (hg : (⊤ : IntermediateField F M).FG)
    (ht : Algebra.trdeg F M = 1) (hx : Transcendental F x) : FiniteDimensional F⟮x⟯ M := by
  letI : Algebra.IsAlgebraic F⟮x⟯ M := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hh := add_le_add (le_refl (Algebra.trdeg F F⟮x⟯)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq,ht,trdeg_singleton hx] at hh
    norm_num at hh
  exact finite_of_fg_of_isAlgebraic (fg_over _ hg)

theorem zero_divisor [IsAlgClosed F] [CharZero M] (hx : Transcendental F x)
    (hf : FiniteDimensional F⟮x⟯ M) :
    ∃ S : Finset (Valuation M ℤᵐ⁰),
      (∀ v, v ∈ S ↔ CurvePlace F v ∧ v x < 1) ∧
      ∑ v ∈ S, placeOrder v x = (Module.finrank F⟮x⟯ M : ℤ) := by
  obtain ⟨_,_,hfrac,ht,he⟩ := parameter_fraction hx
  let R := integralClosure F[X] M
  letI : IsFractionRing R M := integralClosure.isFractionRing_of_finite_extension F⟮x⟯ M
  letI : IsDedekindDomain R := integralClosure.isDedekindDomain F[X] F⟮x⟯ M
  letI : Module.Finite F[X] R := IsIntegralClosure.finite F[X] F⟮x⟯ M R
  have hu (p : F[X]) : algebraMap R M (algebraMap F[X] R p) = aeval x p :=
    (IsScalarTower.algebraMap_apply F[X] R M p).symm.trans (he p)
  letI : NoZeroSMulDivisors F[X] R := by
    constructor
    intro p b hb
    rw [Algebra.smul_def] at hb
    refine (mul_eq_zero.mp hb).imp (fun hp => transcendental_iff_injective.mp hx ?_) id
    rw [← hu,hp,map_zero,map_zero]
  letI := origin_maximal F
  letI : IsAlgClosed (F[X] ⧸ Ideal.span {(X : F[X])}) := origin_closed F
  obtain ⟨S,hS,hs⟩ := adic_sum (M := M) R F⟮x⟯ (X_ne_zero (R := F))
  have hz : algebraMap F[X] M X = x := (he X).trans (aeval_X x)
  rw [hz] at hs
  refine ⟨S,fun v => ?_,hs⟩
  rw [hS,hz]
  constructor
  · rintro ⟨hv,hr,ho⟩
    refine ⟨⟨hv,fun a => ?_⟩,ho⟩
    have hh := hr (algebraMap F[X] R (C a))
    rw [hu,aeval_C] at hh
    exact hh
  · rintro ⟨hv,ho⟩
    exact ⟨hv.1,hv.integral_closure he ho.le,ho⟩

end Septic
