import Septic.MotionsLinearSection

/-! Записка 61. §6. Плоскость подстановок по модулю постоянных в координатах с ведущим коэффициентом на первом месте. -/
namespace Septic.Motions
open Finset Polynomial
open scoped Classical
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
variable {x : Fin n → L} {v : Fin (d+1) → M} {z : Fin d → M}

noncomputable def powerPlane (d : ℕ) (x : Fin n → L) (j : Fin (d+1)) (l : Fin n) :=
  x l ^ (j.rev.val+1)

noncomputable def planePoly (v : Fin (d+1) → M) : M[X] :=
  ∑ j, monomial (j.rev.val+1) (v j)

theorem planePoly_coeff (v : Fin (d+1) → M) (l : Fin (d+1)) :
    (planePoly v).coeff (l.rev.val+1) = v l := by
  rw [planePoly,finset_sum_coeff,sum_eq_single_of_mem l (mem_univ _),coeff_monomial_same]
  intro j _ hj
  rw [coeff_monomial,if_neg (fun he => hj (Fin.rev_injective (Fin.ext (Nat.succ.inj he))))]

theorem planePoly_constant (v : Fin (d+1) → M) : (planePoly v).coeff 0 = 0 := by
  simp [planePoly,finset_sum_coeff,coeff_monomial]

theorem planePoly_degree (v : Fin (d+1) → M) : (planePoly v).natDegree ≤ d+1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [planePoly,finset_sum_coeff]
  apply sum_eq_zero
  intro j _
  rw [coeff_monomial,if_neg (by omega)]

theorem planePoly_monic (z : Fin d → M) :
    let P := planePoly (Fin.cons 1 z)
    P.Monic ∧ P.natDegree = d+1 ∧ P.coeff 0 = 0 := by
  intro P
  have he : P.coeff (d+1) = 1 := by
    simpa [P] using planePoly_coeff (Fin.cons 1 z) 0
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ (planePoly_degree _) he,
    natDegree_eq_of_le_of_coeff_ne_zero (planePoly_degree _) (he.trans_ne one_ne_zero),
    planePoly_constant _⟩

theorem planePoly_values (x : Fin n → L) (v : Fin (d+1) → M) :
    values (algebraMap L M ∘ x) (planePoly v) = combination (powerPlane d x) v := by
  funext l
  simp only [values,Function.comp_apply,planePoly,eval_finset_sum,eval_monomial,
    combination,powerPlane,Algebra.smul_def,map_pow]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem powerPlane_independent (hi : Function.Injective x) (hd : d+1 < n) :
    IndependentClasses (powerPlane d x) := by
  intro v t ht
  have he : planePoly v - C t = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro l
      rw [eval_sub,eval_C,sub_eq_zero,planePoly,eval_finset_sum,← ht l]
      exact sum_congr rfl fun j _ => by rw [eval_monomial,mul_comm];rfl
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt (planePoly_degree _) hd)
      (by rw [natDegree_C];omega))
  funext j
  rw [← planePoly_coeff v j,sub_eq_zero.mp he,coeff_C]
  simp

end Septic.Motions
