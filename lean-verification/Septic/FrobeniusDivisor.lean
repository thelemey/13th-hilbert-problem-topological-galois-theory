import Septic.FrobeniusSeparating

/-! Записка 54. §4. Степень дивизора нулей в характеристике 17 для разделяющей функции. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}

attribute [local instance] Ideal.Quotient.field

theorem separable_zero (h : CurveField F M) (hn : x ∉ pBase F M) :
    ∃ S : Finset (Valuation M ℤᵐ⁰),
      (∀ v, v ∈ S ↔ CurvePlace F v ∧ v x < 1) ∧
      ∑ v ∈ S, placeOrder v x = (Module.finrank F⟮x⟯ M : ℤ) := by
  have hx := outside hn
  letI := separating h hn
  letI := finite_parameter h.fg h.trdeg hx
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

end Septic.Frobenius
