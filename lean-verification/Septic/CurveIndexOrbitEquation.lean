import Septic.CurveIndexOrbitPolynomial

/-! Записка 04. §4. Уравнения трёхчленного семейства над произвольным кольцом. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k M R S : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [CommRing S]
    {j : ℕ} {a b : R} {t : Fin 7 → R} {s : M}

noncomputable def orderedPoly (t : Fin 7 → R) : R[X] := ∏ i, (X-C (t i))
noncomputable def sparse (j : ℕ) (a b : R) : R[X] := X^7 + C a * X^j + C b

theorem ordered_map (f : R →+* S) (t : Fin 7 → R) :
    (orderedPoly t).map f = orderedPoly (f ∘ t) := by
  simp [orderedPoly,Polynomial.map_prod]

theorem sparse_map (f : R →+* S) (j : ℕ) (a b : R) :
    (sparse j a b).map f = sparse j (f a) (f b) := by
  simp [sparse]

theorem sparse_coeff (j : ℕ) (a b : R) (d : ℕ) :
    (sparse j a b).coeff d =
      (if d = 7 then 1 else 0) + (if d = j then a else 0) + if d = 0 then b else 0 := by
  simp [sparse,coeff_X_pow,coeff_C_mul,coeff_C,eq_comm]

theorem ordered_degree [Nontrivial R] (t : Fin 7 → R) : (orderedPoly t).natDegree = 7 := by
  simp [orderedPoly]

theorem ordered_top [Nontrivial R] (t : Fin 7 → R) : (orderedPoly t).coeff 7 = 1 := by
  rw [← ordered_degree t]
  exact (monic_prod_X_sub_C t univ).coeff_natDegree

theorem ordered_factor [IsDomain R] (hj : j < 7) (hi : Function.Injective t)
    (ht : ∀ i, t i ^ 7 + a * t i ^ j + b = 0) :
    orderedPoly t = sparse j a b := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    have hh : (orderedPoly t).eval (t i) = 0 := by
      rw [orderedPoly,eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    simp [hh,sparse,ht]
  rw [Fintype.card_fin]
  refine lt_of_le_of_lt ?_ (by decide : (6:ℕ) < 7)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub,sparse_coeff,if_neg (by omega : n ≠ j),if_neg (by omega : n ≠ 0),
    add_zero,add_zero]
  split
  · next he => rw [he,ordered_top,sub_self]
  next he => rw [coeff_eq_zero_of_natDegree_lt (by rw [ordered_degree]; omega),sub_zero]

end Septic.CurveIndex
