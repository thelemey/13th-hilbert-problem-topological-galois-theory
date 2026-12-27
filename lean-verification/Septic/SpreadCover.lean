import Septic.Spread
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.BaseChange

/-! Записка 39, §§2–3. Конечное накрытие общего слоя продолжается
на конечное накрытие аффинной модели. Знаменатели берутся с базы. -/
namespace Septic
open scoped TensorProduct

variable {T R Y : Type} [CommRing T] [CommRing R] [CommRing Y] [Algebra T R]
    [Algebra T Y] [Algebra R Y] [IsScalarTower T R Y]
    (M : Submonoid T) [IsLocalization M R]

include R in
theorem spread_finite_cover [Module.Finite R Y] :
    ∃ U : Subalgebra T Y, Module.Finite T U ∧
      IsLocalization (Algebra.algebraMapSubmonoid U M) Y := by
  haveI : Algebra.FiniteType R Y := inferInstance
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := Y)
  have he (y : Y) := IsIntegral.exists_multiple_integral_of_isLocalization
    M y (Algebra.IsIntegral.isIntegral (R := R) y)
  choose d hd using he
  let f : Y → Y := fun y => d y • y
  let U := Algebra.adjoin T (f '' (s : Set Y))
  have hf : Module.Finite T U := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.image f)
    rintro _ ⟨y,_,rfl⟩
    exact hd y
  have h (y : Y) : ∃ m : M, y * algebraMap T Y m ∈ U := by
    have hy : y ∈ Algebra.adjoin R (s : Set Y) := by rw [hs]; trivial
    apply Algebra.adjoin_induction (p := fun z _ => ∃ m : M, z * algebraMap T Y m ∈ U)
      _ _ _ _ hy
    · intro a ha
      refine ⟨d a,?_⟩
      rw [mul_comm,← Algebra.smul_def]
      exact Algebra.subset_adjoin ⟨a,ha,rfl⟩
    · intro r
      obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj M r
      change r * algebraMap T R b = algebraMap T R a at hab
      refine ⟨b,?_⟩
      rw [IsScalarTower.algebraMap_apply T R Y,← map_mul,hab,← IsScalarTower.algebraMap_apply]
      exact U.algebraMap_mem a
    · rintro a b _ _ ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨u*v,?_⟩
      rw [Submonoid.coe_mul,map_mul,add_mul,← mul_assoc,
        mul_comm (algebraMap T Y u),← mul_assoc b]
      exact U.add_mem (U.mul_mem hu (U.algebraMap_mem v)) (U.mul_mem hv (U.algebraMap_mem u))
    · rintro a b _ _ ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨u*v,?_⟩
      rw [Submonoid.coe_mul,map_mul,mul_mul_mul_comm]
      exact U.mul_mem hu hv
  refine ⟨U,hf,?_⟩
  constructor
  · rintro ⟨_,b,hb,rfl⟩
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply T R Y]
    exact (IsLocalization.map_units R (⟨b,hb⟩ : M)).map (algebraMap R Y)
  · intro y
    obtain ⟨b,hb⟩ := h y
    exact ⟨(⟨_,hb⟩,⟨algebraMap T U b,b,b.property,rfl⟩),rfl⟩
  · intro a b hab
    obtain rfl : a = b := Subtype.ext hab
    exact ⟨1,rfl⟩

include M in
theorem fraction_of_localization {F : Type} [Field F] [Algebra T F] [Algebra R F]
    [IsScalarTower T R F] [IsFractionRing R F] [FaithfulSMul T F] :
    IsFractionRing T F := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,hx⟩ := IsFractionRing.div_surjective (A := R) x
  obtain ⟨⟨u,d⟩,hu⟩ := IsLocalization.surj M a
  obtain ⟨⟨v,e⟩,hv⟩ := IsLocalization.surj M b
  change a * algebraMap T R d = algebraMap T R u at hu
  change b * algebraMap T R e = algebraMap T R v at hv
  have hd := ((IsLocalization.map_units R d).map (algebraMap R F)).ne_zero
  have he := ((IsLocalization.map_units R e).map (algebraMap R F)).ne_zero
  refine ⟨u*e,v*d,?_⟩
  rw [← hx,IsScalarTower.algebraMap_apply T R F,IsScalarTower.algebraMap_apply T R F,
    map_mul (algebraMap T R) u,map_mul (algebraMap T R) v,← hu,← hv]
  simp only [map_mul,mul_assoc]
  rw [mul_comm (algebraMap R F (algebraMap T R e)) (algebraMap R F (algebraMap T R d)),
    mul_div_mul_right _ _ (mul_ne_zero hd he)]

end Septic
