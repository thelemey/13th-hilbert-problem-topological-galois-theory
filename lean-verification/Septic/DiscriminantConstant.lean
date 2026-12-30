import Septic.MotionsCoefficient
import Septic.ConstantDegree

/-! Записка 61, §5. Минимальный многочлен общего значения и
несократимая дробь с приведённым знаменателем. -/
namespace Septic.Motions
open Polynomial
variable {k M A : Type} [Field k] [Field M] [Field A]
    [Algebra k M] [Algebra k A] [Algebra M A]
    {D : Derivation k M M} {d : Derivation k A A} {P Q : M[X]}

theorem diff_monic_zero (h : Q.Monic) (hv : Q ∣ diff D Q) : diff D Q = 0 := by
  by_contra hn
  have he := le_antisymm (diff_degree D Q) (natDegree_le_of_dvd hv hn)
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,he,coeff_diff,coeff_natDegree,h.leadingCoeff,Derivation.map_one_eq_zero]

theorem invariant_reduced (hc : IsCoprime P Q) (hm : Q.Monic)
    (hi : diff D P * Q = P * diff D Q) : diff D P = 0 ∧ diff D Q = 0 := by
  have hv : Q ∣ diff D Q := hc.symm.dvd_of_dvd_mul_left
    (by rw [← hi]; exact dvd_mul_left _ _)
  have he := diff_monic_zero hm hv
  rw [he,mul_zero] at hi
  exact ⟨(mul_eq_zero.mp hi).resolve_right hm.ne_zero,he⟩

theorem invariant_minpoly (h : ExtendsDerivation D d) {b : A} (hb : IsIntegral M b)
    (hd : d b = 0) : diff D (minpoly M b) = 0 := by
  ext i
  rw [coeff_diff,coeff_zero]
  exact h.minpoly_coeff hb hd i

theorem invariant_root [CharZero M] (h : ExtendsDerivation D d)
    (hp : P ≠ 0) (hd : diff D P = 0) {b : A} (hz : aeval b P = 0) : d b = 0 := by
  have he : P ∈ lifts (algebraMap (constants D) M) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    have hc : D (P.coeff i) = 0 := by rw [← coeff_diff,hd,coeff_zero]
    exact ⟨⟨_,hc⟩,rfl⟩
  obtain ⟨Q,hq⟩ := (mem_lifts _).mp he
  apply kills_algebraic (E := constants D) d
  · intro a
    rw [IsScalarTower.algebraMap_apply (constants D) M A,h]
    exact (congrArg (algebraMap M A) (show D (a : M) = 0 from a.property)).trans (map_zero _)
  refine ⟨Q,?_,?_⟩
  · intro he'
    apply hp
    rw [← hq,he',Polynomial.map_zero]
  rw [← aeval_map_algebraMap M,hq,hz]

end Septic.Motions
