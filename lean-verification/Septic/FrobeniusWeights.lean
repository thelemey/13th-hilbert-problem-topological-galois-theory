import Septic.FrobeniusAdjoints
import Septic.SepticVelocity

/-! Записка 54. §5. Равенство нулю суммы с весами Лагранжа при степени числителя меньше шести. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety
open scoped Classical
variable {R : Type} [Field R] {z : Label → R} {l s : R}

noncomputable def deleted (z : Label → R) (i : Label) :=
  ∏ j ∈ univ.erase i, (X-C (z j))

theorem deleted_deg (z : Label → R) (i : Label) : (deleted z i).natDegree = 6 := by
  unfold deleted
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp [card_erase_of_mem,Label]

theorem deleted_top (z : Label → R) (i : Label) : (deleted z i).coeff 6 = 1 := by
  have hm : (deleted z i).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  rw [← deleted_deg z i,hm.coeff_natDegree]

theorem deleted_other (z : Label → R) {i j : Label} (h : i ≠ j) :
    aeval (z j) (deleted z i) = 0 := by
  rw [deleted,map_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ _⟩) (by rw [map_sub,aeval_X,aeval_C];simp)

theorem deleted_self (hp : sevenPolynomial z = poly l s) (i : Label) :
    aeval (z i) (deleted z i) = velocity l (z i) := by
  have he : sevenPolynomial z = (X-C (z i))*deleted z i :=
    (mul_prod_erase univ (fun j => X-C (z j)) (mem_univ i)).symm
  have hh : aeval (z i) (deleted z i) = eval (z i) (deleted z i) := rfl
  rw [← eval_derivative l s,← hp,he,derivative_mul,hh]
  simp

variable (hi : Function.Injective z) (hp : sevenPolynomial z = poly l s)
include hi hp

theorem velocity_ne (i : Label) : velocity l (z i) ≠ 0 := by
  rw [← deleted_self hp i,deleted,map_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [map_sub,aeval_X,aeval_C]
  exact sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1.symm)

theorem weights (P : R[X]) (hd : P.natDegree < 6) :
    ∑ i, aeval (z i) P / velocity l (z i) = 0 := by
  let c (i) := aeval (z i) P / velocity l (z i)
  let Q (i) := C (c i)*deleted z i
  have he : ∑ i, Q i = P := by
    apply sub_eq_zero.mp
    apply vanishes_at_seven hi
    · refine (natDegree_sub_le _ _).trans (max_le ?_ hd.le)
      apply natDegree_sum_le_of_forall_le
      intro i _
      dsimp only [Q]
      exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add,deleted_deg])
    intro i
    rw [map_sub,map_sum,sum_eq_single_of_mem i (mem_univ _)]
    · dsimp only [Q]
      rw [map_mul,aeval_C,deleted_self hp]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (velocity_ne hi hp i))
    intro j _ hj
    dsimp only [Q]
    rw [map_mul,deleted_other z hj,mul_zero]
  have hh := congrArg (fun p : R[X] => p.coeff 6) he
  simpa only [Q,finset_sum_coeff,coeff_C_mul,deleted_top,mul_one,coeff_eq_zero_of_natDegree_lt hd] using hh

end Septic.Frobenius
