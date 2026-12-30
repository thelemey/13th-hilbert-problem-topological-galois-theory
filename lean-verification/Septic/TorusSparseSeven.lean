import Septic.TorusSparse
import Septic.VandermondeSign
import Septic.TorusRank

/-! Записка 57. §4. Удаление общего масштаба у трёх пар и нуля. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}

open Polynomial

theorem sparse_seven [CharZero Ω] (x : Label → Ω)
    (e : Equiv.Perm Label) (h : ∀ i, x (e i) = -x i) (j : Label) (hj : x j = 1) :
    let P := pointsPolynomial univ x
    P.coeff 1 = -(1 + P.coeff 5 + P.coeff 3) := by
  intro P
  have hd : P.natDegree = 7 := by
    unfold P pointsPolynomial
    rw [natDegree_finset_prod_X_sub_C_eq_card,card_univ,Fintype.card_fin]
  have hm : P.Monic := monic_prod_X_sub_C _ _
  have ht : P.coeff 7 = 1 := hd ▸ hm.coeff_natDegree
  have hz : P.eval 1 = 0 := by
    rw [← hj]
    unfold P pointsPolynomial
    rw [eval_prod]
    exact prod_eq_zero (mem_univ j) (by simp)
  have he (i : ℕ) (hi : i%2 = 0) : P.coeff i = 0 := sparse_coeff x e h (by omega)
  conv_lhs at hz => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree < 8 by omega)]
  simp only [sum_range_succ,sum_range_zero,eval_add,eval_zero,eval_mul,eval_C,eval_pow,eval_X,
    one_pow,mul_one,ht,he 0 rfl,he 2 rfl,he 4 rfl,he 6 rfl] at hz
  linear_combination hz

theorem sparse_seven_bound [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (x : Label → Ω) (e : Equiv.Perm Label) (h : ∀ i, x (e i) = -x i)
    (j : Label) (hj : x j = 1) : Algebra.trdeg k (unorderedField k x) ≤ 2 := by
  let P := pointsPolynomial univ x
  let z := ![P.coeff 5,P.coeff 3]
  let L := generated k z
  have hd : P.natDegree = 7 := by
    unfold P pointsPolynomial
    rw [natDegree_finset_prod_X_sub_C_eq_card,card_univ,Fintype.card_fin]
  have hm : P.Monic := monic_prod_X_sub_C _ _
  have h₅ : P.coeff 5 ∈ L := (inside k z 0).property
  have h₃ : P.coeff 3 ∈ L := (inside k z 1).property
  have he : unorderedField k x ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change P.coeff i ∈ L
    by_cases hn : 7 < i
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)]
      exact zero_mem _
    by_cases hh : i%2 = 0
    · rw [show P.coeff i = 0 from sparse_coeff x e h (by omega)]
      exact zero_mem _
    rcases (show i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl
    · rw [show P.coeff 1 = _ from sparse_seven x e h j hj]
      exact neg_mem (add_mem (add_mem (one_mem _) h₅) h₃)
    · exact h₃
    · exact h₅
    rw [← hd,hm.coeff_natDegree]
    exact one_mem _
  apply (trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans
  simpa using trdeg_generators k z

theorem unordered_bound (h : Algebra.trdeg k (unorderedField k x) ≤ 2)
    (hy : ∀ i, y i ∈ generated k x) : Algebra.trdeg k (unorderedField k y) ≤ 2 := by
  let D := unorderedField k x
  let A := algebraicClosure D Ω
  have hx : generated k x ≤ A.restrictScalars k :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i =>
      mem_algebraicClosure_iff.mpr (unordered_algebraic k x i))
  have hl : unorderedField k y ≤ A.restrictScalars k :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j => points_coeff_mem (fun i => hx (hy i)) j)
  apply (trdeg_le_of_injective (inclusion hl) (inclusion hl).injective).trans
  change Algebra.trdeg k A ≤ 2
  rw [trdeg_algebraic k D A]
  exact h

end Septic.Torus
