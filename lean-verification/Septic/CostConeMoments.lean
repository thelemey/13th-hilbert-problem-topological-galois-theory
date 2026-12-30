import Septic.CostConeDimension
import Septic.CostFree
import Mathlib.RingTheory.Polynomial.Vieta

/-! Записка 60. §4. Уравнения конуса эквивалентны обращениям степенных сумм в нуль. -/
namespace Septic.Cost
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ}
variable {P : Ideal (RootRing k (m+r))}
open Finset
variable {M : Type} [Field M] [Algebra k M]

theorem rev_eval (k : Type) [Field k] [Algebra k M] (x : Fin n → M)
    {j : ℕ} (hj : j ≤ n) :
    (rev x).coeff j = (-1:M)^j * aeval x (esymm (Fin n) k j) := by
  let S := univ.val.map x
  have hc : S.card = n := by simp [S]
  have he := Multiset.prod_X_sub_C_coeff S (k:=n-j) (by omega)
  rw [hc,Nat.sub_sub_self hj] at he
  rw [rev_coeff x hj,aeval_esymm_eq_multiset_esymm]
  unfold S at he
  rw [Multiset.map_map] at he
  exact he

theorem moments_of_rev {x : Fin n → M} (h : ∀ i : Fin m, (rev x).coeff (i.val+1) = 0) :
    Moments m x := by
  intro i
  have he := newton x i.val
  rw [h i,zero_mul,Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),rev_zero,
    one_mul,Nat.sub_zero] at he
  · exact neg_eq_zero.mp he.symm
  intro j hj hn
  have hh : (rev x).coeff j = 0 := by
    obtain _|j := j
    · contradiction
    exact h ⟨j,by have := mem_range.mp hj;omega⟩
  rw [hh,zero_mul]

theorem cone_moments [CharZero M] (x : Fin (m+r) → M) :
    coneIdeal k m r ≤ RingHom.ker (aeval x) ↔ Moments m x := by
  rw [coneIdeal,Ideal.span_le]
  constructor
  · intro h
    apply moments_of_rev
    intro i
    have hh : aeval x (esymm (Fin (m+r)) k (i.val+1)) = 0 := h (Set.mem_range_self i)
    rw [rev_eval k x (by omega),hh,mul_zero]
  intro h
  rintro _ ⟨i,rfl⟩
  have he := h.coeff (j:=i.val+1) (by omega) (by omega) (by omega)
  rw [← rev_coeff x (by omega),rev_eval k x (by omega)] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end Septic.Cost
