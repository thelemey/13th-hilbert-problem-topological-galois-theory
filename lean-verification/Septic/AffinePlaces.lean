import Septic.CurveSupport

/-! Записки 45–46. Одна конечнопорождённая аффинная модель
поля кривой даёт локализации во всех местах, где x цела. -/
namespace Septic
open Finset IntermediateField Polynomial
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}

theorem exists_center {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R M]
    [IsFractionRing R M] {v : Valuation M ℤᵐ⁰} (hv : Function.Surjective v)
    (hr : ∀ a : R, v (algebraMap R M a) ≤ 1) :
    ∃ P : IsDedekindDomain.HeightOneSpectrum R, P.valuation M = v := by
  obtain ⟨π,hπ,ho⟩ := uniformizer_order hv
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (A := R) π
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_div] at he
    exact hπ he.symm
  have hb : algebraMap R M b ≠ 0 := by
    intro hz
    rw [hz,div_zero] at he
    exact hπ he.symm
  have hh := (order_pos v hπ).mp (by omega)
  have he' : v (algebraMap R M a) < 1 := by
    rw [(div_eq_iff hb).mp he,map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (WithZero.zero_le _) hh (hr b)
  obtain ⟨P,_,hP⟩ := adic_center hv hr ha he'
  exact ⟨P,hP⟩

def AffineAt (R : Subalgebra F M) (v : Valuation M ℤᵐ⁰) : Prop :=
  (∀ a ∈ R, v a ≤ 1) ∧
  (∀ a, v a ≤ 1 → ∃ b ∈ R, ∃ c ∈ R, v c = 1 ∧ a = b/c)

theorem CurveField.affine_places [CharZero M] (h : CurveField F M) (hx : Transcendental F x) :
    ∃ R : Subalgebra F M, R.FG ∧ ∀ v, CurvePlace F v → v x ≤ 1 → AffineAt R v := by
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨_,_,_,_,he⟩ := parameter_fraction hx
  letI : IsScalarTower F F[X] M := IsScalarTower.of_algebraMap_eq (by
    intro a
    rw [he]
    exact (aeval_C x a).symm)
  let A := integralClosure F[X] M
  letI : IsFractionRing A M := integralClosure.isFractionRing_of_finite_extension F⟮x⟯ M
  letI : IsDedekindDomain A := integralClosure.isDedekindDomain F[X] F⟮x⟯ M
  letI : Module.Finite F[X] A := IsIntegralClosure.finite F[X] F⟮x⟯ M A
  let R := A.restrictScalars F
  have ht : Algebra.FiniteType F A :=
    Algebra.FiniteType.trans (S := F[X]) inferInstance inferInstance
  refine ⟨R,?_,fun v hv hl => ?_⟩
  · exact (Subalgebra.fg_iff_finiteType R).mpr ht
  have hr := hv.integral_closure he hl
  obtain ⟨P,hP⟩ := exists_center hv.1 hr
  refine ⟨fun a ha => hr ⟨a,ha⟩,fun a ha => ?_⟩
  obtain ⟨c,hc,d,hd⟩ := adic_local (P := P) (x := a) (by rw [hP];exact ha)
  exact ⟨d.val,d.property,c.val,c.property,le_antisymm (hr c) (le_of_not_gt fun hh =>
    hc ((P.valuation_lt_one_iff_mem (K := M) c).mp (hP.symm ▸ hh))),hd⟩

end Septic
