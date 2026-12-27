import Septic.PlacePole
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! Записки 45–46. Целое в P-адическом нормировании дробного
поля дедекиндова кольца имеет знаменатель вне P. -/
namespace Septic
open IsDedekindDomain
open scoped WithZero
variable {R M : Type} [CommRing R] [IsDedekindDomain R] [Field M]
    [Algebra R M] [IsFractionRing R M] {P : HeightOneSpectrum R}

theorem adic_power {b : R} (P : HeightOneSpectrum R) (hb : b ≠ 0) :
    ∃ n : ℕ, P.intValuation b = WithZero.exp (-(n : ℤ)) ∧
      ∃ I : Ideal R, Ideal.span {b} = P.asIdeal ^ n * I ∧ ¬ I ≤ P.asIdeal := by
  classical
  obtain ⟨n,hn⟩ : ∃ n : ℕ, P.intValuation b = WithZero.exp (-(n : ℤ)) :=
    ⟨_,P.intValuation_if_neg hb⟩
  obtain ⟨I,hI⟩ := (P.intValuation_le_pow_iff_dvd b n).mp hn.le
  refine ⟨n,hn,I,hI,fun he => ?_⟩
  have hh : P.asIdeal ^ (n+1) ∣ Ideal.span {b} := by
    rw [hI,pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr he)
  have hl : P.intValuation b ≤ WithZero.exp (-((n+1 : ℕ) : ℤ)) :=
    (P.intValuation_le_pow_iff_dvd b (n+1)).mpr hh
  rw [hn,WithZero.exp_le_exp] at hl
  omega

theorem adic_clear {a b : R} (hb : b ≠ 0) (h : P.intValuation a ≤ P.intValuation b) :
    ∃ c ∉ P.asIdeal, ∃ d : R, a*c = b*d := by
  obtain ⟨n,hn,I,hI,hi⟩ := adic_power P hb
  obtain ⟨c,hc,hc'⟩ := SetLike.not_le_iff_exists.mp hi
  have ha := (P.intValuation_le_pow_iff_mem a n).mp (h.trans hn.le)
  have hh : a*c ∈ Ideal.span {b} := by
    rw [hI]
    exact Ideal.mul_mem_mul ha hc
  exact ⟨c,hc',Ideal.mem_span_singleton.mp hh⟩

theorem adic_local {x : M} (h : P.valuation M x ≤ 1) :
    ∃ c ∉ P.asIdeal, ∃ d : R, x = algebraMap R M d / algebraMap R M c := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hn := (IsFractionRing.injective R M).ne hb'
  rw [map_zero] at hn
  rw [Valuation.map_div,div_le_one₀ (lt_of_le_of_ne (WithZero.zero_le _)
    (val_ne_zero _ hn).symm),P.valuation_of_algebraMap,P.valuation_of_algebraMap] at h
  obtain ⟨c,hc,d,he⟩ := adic_clear hb' h
  have hc' : c ≠ 0 := by rintro rfl; exact hc (zero_mem _)
  have hm := (IsFractionRing.injective R M).ne hc'
  rw [map_zero] at hm
  exact ⟨c,hc,d,by rw [div_eq_div_iff hn hm,← map_mul,he,map_mul,mul_comm]⟩

end Septic
