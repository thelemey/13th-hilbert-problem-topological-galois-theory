import Septic.OverValuation
import Septic.AffinePlaces

/-! Записка 45. Ограничение нормирования с произвольной группой
значений на одномерное поле функций имеет дискретную нормировку. -/
namespace Septic
open IsDedekindDomain IsLocalRing
open scoped WithZero
variable {M Γ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation M Γ} {v : Valuation M ℤᵐ⁰}
    {F : Type} [Field F] [Algebra F M] {x : M}
open Polynomial IntermediateField
open scoped IntermediateField

theorem over_integral {A : Type} [CommRing A] [Algebra A M]
    (ha : ∀ a : A, w (algebraMap A M a) ≤ 1) (hx : IsIntegral A x) : w x ≤ 1 := by
  letI : Algebra A w.integer := ((algebraMap A M).codRestrict w.integer ha).toAlgebra
  letI : IsScalarTower A w.integer M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp hx.tower_top

theorem over_polynomial (hc : ∀ a : F, w (algebraMap F M a) ≤ 1)
    (hx : w x ≤ 1) (p : F[X]) : w (aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact w.map_add_le hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
    exact mul_le_one₀ (hc a) zero_le' (pow_le_one₀ zero_le' hx)

theorem CurveField.normalize_extension [CharZero M] (h : CurveField F M)
    (hc : ∀ a : F, w (algebraMap F M a) ≤ 1)
    (hx : Transcendental F x) (hw : w x < 1) :
    ∃ v, CurvePlace F v ∧ OverValuation v w ∧ v x < 1 := by
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨_,_,_,_,he⟩ := parameter_fraction hx
  let R := integralClosure F[X] M
  letI : IsFractionRing R M := integralClosure.isFractionRing_of_finite_extension F⟮x⟯ M
  letI : IsDedekindDomain R := integralClosure.isDedekindDomain F[X] F⟮x⟯ M
  have hr (a : R) : w (algebraMap R M a) ≤ 1 :=
    over_integral (A := F[X]) (fun p => by rw [he];exact over_polynomial hc hw.le p) a.property
  have ht : algebraMap R M (algebraMap F[X] R X) = x := by
    rw [← IsScalarTower.algebraMap_apply,he,aeval_X]
  have hn : algebraMap F[X] R X ≠ 0 := by
    intro hz
    rw [hz,map_zero] at ht
    exact hx (ht ▸ isAlgebraic_zero)
  obtain ⟨P,_,hp⟩ := over_valuation_center hr hn (by rw [ht];exact hw)
  exact ⟨_,⟨P.valuation_surjective M,fun a => hp.reflect (hc a)⟩,hp,hp.reflect_lt hw⟩

end Septic
