import Septic.CurveModel
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-! Взаимно обратная переменная Y=1/X переводит уравнение
локальных ветвей в Y^(m+2) - t(Y^m - 1) = 0 при t=1/s².
Этот многочлен неприводим над k(t) по Эйзенштейну. -/
namespace Septic.Curve
open Polynomial IntermediateField
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {m : ℕ} {R : Type} [CommRing R] [IsDomain R]

noncomputable def cover (m : ℕ) (t : R) : R[X] := X^(m+2) - C t * (X^m - 1)

theorem low_degree (m : ℕ) (t : R) :
    (C t * (X^m - 1)).degree < ↑(m+2 : ℕ) := by
  refine lt_of_le_of_lt (degree_mul_le _ _) ?_
  have h : (X^m - (1 : R[X])).degree ≤ ↑m := by
    refine (degree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [degree_X_pow]
    · rw [degree_one]
      exact_mod_cast Nat.zero_le m
  have he := add_le_add (degree_C_le (a := t)) h
  rw [zero_add] at he
  exact he.trans_lt (by exact_mod_cast (show m < m+2 by omega))

theorem cover_monic (m : ℕ) (t : R) : (cover m t).Monic := monic_X_pow_sub (low_degree m t)

theorem cover_degree (m : ℕ) (t : R) : (cover m t).degree = (m+2 : ℕ) := by
  unfold cover
  rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_degree m t),degree_X_pow]

theorem cover_prime (hm : 0 < m) {t : R} (ht : Prime t) : Irreducible (cover m t) := by
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime ht.ne_zero).mpr ht)
  · rw [(cover_monic m t).leadingCoeff,Ideal.mem_span_singleton]
    exact ht.not_dvd_one
  · intro j hj
    rw [cover_degree] at hj
    have hj' : j < m+2 := by exact_mod_cast hj
    rw [Ideal.mem_span_singleton,cover,coeff_sub,coeff_C_mul,coeff_X_pow,
      if_neg hj'.ne,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · rw [cover_degree]
    exact_mod_cast (show 0 < m+2 by omega)
  · have hc : (cover m t).coeff 0 = t := by
      simp [cover,coeff_X_pow,hm.ne]
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,hc]
    intro he
    have hh : t^2 ∣ t^1 := by rwa [pow_one]
    exact (by decide : ¬2 ≤ 1) ((pow_dvd_pow_iff ht.ne_zero ht.not_unit).mp hh)
  · exact (cover_monic m t).isPrimitive

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem cover_irreducible (hm : 0 < m) {t : F} (ht : Transcendental k t) :
    Irreducible (cover m (AdjoinSimple.gen k t)) := by
  let R := Algebra.adjoin k ({t} : Set F)
  let e := AlgEquiv.ofInjective (aeval t) (transcendental_iff_injective.mp ht)
  let f := Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k t).symm
  let r : R := (e.trans f) X
  have hr : Prime r := (MulEquiv.prime_iff (e.trans f)).mpr prime_X
  letI : IsIntegrallyClosed R := integrallyClosed_line ht
  have hi := ((cover_monic m r).irreducible_iff_irreducible_map_fraction_map
    (K := k⟮t⟯)).mp (cover_prime hm hr)
  have he : algebraMap R k⟮t⟯ r = AdjoinSimple.gen k t := by
    apply Subtype.ext
    exact aeval_X t
  simpa only [cover,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_one,map_C,map_X,he] using hi

end Septic.Curve
