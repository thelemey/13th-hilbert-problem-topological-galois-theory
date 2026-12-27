import Septic.FiniteGeneration
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! Записка 39, §§2–3. Построение нормальной аффинной модели
одномерного поля функций нормализацией аффинной прямой. -/
namespace Septic
open IntermediateField Polynomial
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {C E : Type} [Field C] [Field E] [Algebra C E]

theorem integrallyClosed_line {x : E} (hx : Transcendental C x) :
    IsIntegrallyClosed (Algebra.adjoin C ({x} : Set E)) := by
  let e := AlgEquiv.ofInjective (aeval x) (transcendental_iff_injective.mp hx)
  let f := Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval C x).symm
  exact IsIntegrallyClosed.of_equiv (e.trans f).toRingEquiv

theorem finite_normalization (R L E : Type) [CommRing R] [Field L] [Field E]
    [Algebra R L] [Algebra R E] [Algebra L E] [IsScalarTower R L E]
    [IsDomain R] [IsFractionRing R L] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [FiniteDimensional L E] [Algebra.IsSeparable L E] :
    Module.Finite R (integralClosure R E) ∧ IsFractionRing (integralClosure R E) E ∧
    IsIntegrallyClosed (integralClosure R E) := by
  letI : IsFractionRing (integralClosure R E) E :=
    IsIntegralClosure.isFractionRing_of_finite_extension R L E _
  refine ⟨IsIntegralClosure.finite R L E _,inferInstance,?_⟩
  apply (isIntegrallyClosed_iff E).mpr
  intro x hx
  exact ⟨⟨x,isIntegral_trans (R := R) x hx⟩,rfl⟩

def NormalModel (S : Subalgebra C E) : Prop :=
  Algebra.FiniteType C S ∧ IsFractionRing S E ∧ IsIntegrallyClosed S

theorem curve_model [CharZero E] {x : E} (hx : Transcendental C x)
    (hf : FiniteDimensional C⟮x⟯ E) :
    ∃ S : Subalgebra C E, NormalModel S ∧ x ∈ S := by
  let R := Algebra.adjoin C ({x} : Set E)
  haveI : Algebra.FiniteType C R := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton x)
  letI := Algebra.FiniteType.isNoetherianRing C R
  letI := integrallyClosed_line hx
  obtain ⟨hfin,hfrac,hcl⟩ := finite_normalization R C⟮x⟯ E
  let S := (integralClosure R E).restrictScalars C
  have ht : Algebra.FiniteType C (integralClosure R E) :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  refine ⟨S,⟨ht,hfrac,hcl⟩,?_⟩
  exact (integralClosure R E).algebraMap_mem
    (⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩ : R)

variable {k : Type} [Field k] [Algebra k E]

theorem surface_curve_model [CharZero E] (D : IntermediateField k E)
    (h : (⊤ : IntermediateField k E).FG) (ht : Algebra.trdeg k E = 3)
    (hd : Algebra.trdeg k D = 2) :
    ∃ S : Subalgebra D E, NormalModel S ∧ ∃ x ∈ S, Transcendental D x := by
  obtain ⟨x,hx,hfx⟩ := one_variable D h ht hd
  obtain ⟨S,hS,hm⟩ := curve_model hx hfx
  exact ⟨S,hS,x,hm,hx⟩

end Septic
