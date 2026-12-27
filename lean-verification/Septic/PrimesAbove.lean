import Septic.AdicRamification

/-! Записки 45–46. Нормированные места над главным максимальным
идеалом в точности отвечают простым делителям его продолжения. -/
namespace Septic
open IsDedekindDomain Ideal Finset
open scoped WithZero
attribute [local instance] Ideal.Quotient.field
variable {A R M : Type} [CommRing A] [CommRing R] [IsDedekindDomain R] [Algebra A R]
    [Field M] [Algebra R M] [IsFractionRing R M] [NoZeroSMulDivisors A R]
    {x : A}

theorem mem_over_point (hx : x ≠ 0) [(span {x}).IsMaximal] (P : HeightOneSpectrum R) :
    P.asIdeal ∈ primesOverFinset (span {x}) R ↔ algebraMap A R x ∈ P.asIdeal := by
  have hn := mt span_singleton_eq_bot.mp hx
  rw [← Finset.mem_coe,coe_primesOverFinset hn R]
  constructor
  · rintro ⟨_,h⟩
    exact show x ∈ P.asIdeal.under A from
      h.1 ▸ (subset_span (Set.mem_singleton x))
  · intro h
    exact ⟨P.isPrime,⟨Ideal.IsMaximal.eq_of_le (inferInstance : (span {x}).IsMaximal)
      (comap_ne_top _ P.isPrime.ne_top) (by rw [span_singleton_le_iff_mem];exact h)⟩⟩

theorem over_point_iff (hx : x ≠ 0) [(span {x}).IsMaximal]
    {v : Valuation M ℤᵐ⁰} :
    (∃ P : ↥(primesOverFinset (span {x}) R), (overPoint P).valuation M = v) ↔
      Function.Surjective v ∧ (∀ a : R, v (algebraMap R M a) ≤ 1) ∧
        v (algebraMap R M (algebraMap A R x)) < 1 := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨(overPoint P).valuation_surjective M,(overPoint P).valuation_le_one,
      ((overPoint P).valuation_lt_one_iff_mem _).mpr ((mem_over_point hx _).mp P.property)⟩
  · rintro ⟨hv,hr,he⟩
    have hn : algebraMap A R x ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A R)).mpr hx
    obtain ⟨P,hP,h⟩ := adic_center hv hr hn he
    exact ⟨⟨P.asIdeal,(mem_over_point hx P).mpr hP⟩,h⟩

end Septic
