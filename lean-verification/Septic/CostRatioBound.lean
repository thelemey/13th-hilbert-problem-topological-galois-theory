import Septic.CostConeMoments
import Septic.TorusRank

/-! Записка 60. §4. Верхняя оценка размерности произвольной проективной карты конуса. -/
namespace Septic.Cost
open Finset Torus IntermediateField Polynomial
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {m n d : ℕ} {x : Fin n → M}

theorem anchor_bound [CharZero M] (k : Type) [Field k] [Algebra k M]
    (he : n = m + (d+1)) (h : Moments m x) (a : Fin n) (ha : x a = 1) :
    Algebra.trdeg k (generated k x) ≤ d := by
  let f := pointsPolynomial univ x
  let y (i : Fin d) := f.coeff (i.val+1)
  let L := generated k y
  have hn : f.natDegree = n := by simp [f,pointsPolynomial]
  have hm : f.Monic := monic_prod_X_sub_C x univ
  have hp (j : ℕ) : f.coeff (j+1) ∈ L := by
    rcases lt_trichotomy (j+1) n with hl|hu|hu
    · by_cases hj : j < d
      · exact (inside k y ⟨j,hj⟩).property
      have hh := h.coeff (j:=n-(j+1)) (by omega) (by omega) (by omega)
      rw [Nat.sub_sub_self hl.le] at hh
      exact (show f.coeff (j+1) = 0 from hh) ▸ zero_mem L
    · rw [hu,← hn,hm.coeff_natDegree]
      exact one_mem _
    rw [coeff_eq_zero_of_natDegree_lt (hn.trans_lt hu)]
    exact zero_mem _
  have hz : f.eval 1 = 0 := by
    unfold f
    rw [pointsPolynomial,eval_prod]
    exact prod_eq_zero (mem_univ a) (by simp [ha])
  rw [eval_eq_sum_range] at hz
  simp only [one_pow,mul_one,sum_range_succ'] at hz
  have hl : unorderedField k x ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change f.coeff i ∈ L
    obtain _|j := i
    · rw [eq_neg_of_add_eq_zero_right hz]
      exact neg_mem (sum_mem fun j _ => hp j)
    exact hp j
  let B := unorderedField k x
  have hi : generated k x ≤ (algebraicClosure B M).restrictScalars k :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i =>
      mem_algebraicClosure_iff.mpr (unordered_algebraic k x i))
  have ht : Algebra.trdeg k (generated k x) ≤ Algebra.trdeg k (algebraicClosure B M) :=
    trdeg_le_of_injective (inclusion hi) (inclusion hi).injective
  rw [trdeg_algebraic k B (algebraicClosure B M)] at ht
  exact ht.trans ((trdeg_le_of_injective (inclusion hl) (inclusion hl).injective).trans
    (by simpa only [Cardinal.mk_fin] using trdeg_generators k y))

end Septic.Cost
