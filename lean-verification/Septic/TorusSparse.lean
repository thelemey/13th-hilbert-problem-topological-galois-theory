import Septic.TorusDifferences
import Septic.TwoParameters

/-! Записка 57. §4. Поле коэффициентов набора из противоположных пар имеет степень трансцендентности не выше ⌊n/2⌋. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {G : Type} [Group G] {π : G →* Equiv.Perm (Fin n)} {a : Fin n → Fin n}

open Polynomial

theorem reflect_coeff (P : Polynomial Ω) (j : ℕ) :
    (aeval (-X : Polynomial Ω) P).coeff j = (-1)^j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,
      show algebraMap Ω (Polynomial Ω) = C from rfl,neg_eq_neg_one_mul (X : Polynomial Ω),mul_pow,
      show (-1:Polynomial Ω) = C (-1) by simp,← map_pow,coeff_C_mul,coeff_C_mul,
      coeff_C_mul,coeff_X_pow]
    by_cases hn : n = j
    · subst j;simp [mul_comm]
    simp [Ne.symm hn]

theorem reflect_points (x : Fin n → Ω) (e : Equiv.Perm (Fin n)) (h : ∀ i, x (e i) = -x i) :
    aeval (-X : Polynomial Ω) (pointsPolynomial univ x) =
      C ((-1:Ω)^n) * pointsPolynomial univ x := by
  rw [pointsPolynomial,map_prod]
  calc
    _ = ∏ i, (-1:Polynomial Ω) * (X-C (x (e i))) := by
      apply prod_congr rfl
      intro i _
      rw [map_sub,aeval_X,aeval_C,h,map_neg,show algebraMap Ω (Polynomial Ω) = C from rfl]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,map_pow,map_neg,map_one]
      exact congrArg (_ * ·) (Equiv.prod_comp e (fun i => (X-C (x i))))

theorem sparse_coeff [CharZero Ω] (x : Fin n → Ω) (e : Equiv.Perm (Fin n)) (h : ∀ i, x (e i) = -x i)
    {j : ℕ} (hj : j%2 ≠ n%2) : (pointsPolynomial univ x).coeff j = 0 := by
  have hh := reflect_coeff (pointsPolynomial univ x) j
  rw [reflect_points x e h,coeff_C_mul,neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two j] at hh
  by_contra hn
  have he := mul_right_cancel₀ hn hh
  rcases (show j%2 = 0 ∧ n%2 = 1 ∨ j%2 = 1 ∧ n%2 = 0 by omega) with
    ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> norm_num [h₁,h₂] at he

theorem sparse_field [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (x : Fin n → Ω) (e : Equiv.Perm (Fin n)) (h : ∀ i, x (e i) = -x i) :
    Algebra.trdeg k (unorderedField k x) ≤ ↑(n/2) := by
  let P := pointsPolynomial univ x
  let z (i : Fin (n/2)) := P.coeff (2*i.val+n%2)
  let L := generated k z
  have hd : P.natDegree = n := by
    rw [show P = pointsPolynomial univ x from rfl,pointsPolynomial,
      natDegree_finset_prod_X_sub_C_eq_card,card_univ,Fintype.card_fin]
  have hm : P.Monic := monic_prod_X_sub_C _ _
  have he : unorderedField k x = L := by
    apply le_antisymm <;> apply adjoin_le_iff.mpr
    · rintro _ ⟨j,rfl⟩
      change P.coeff j ∈ L
      rcases lt_trichotomy j n with hj|hj|hj
      · by_cases hh : j%2 = n%2
        · let i : Fin (n/2) := ⟨j/2,by omega⟩
          rw [show j = 2*i.val+n%2 by dsimp [i];omega]
          exact (inside k z i).property
        rw [show P.coeff j = 0 from sparse_coeff x e h hh]
        exact zero_mem _
      · rw [hj,← hd,hm.coeff_natDegree]
        exact one_mem _
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)]
      exact zero_mem _
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin k _ (Set.mem_range_self (2*i.val+n%2))
  rw [he]
  have ht := trdeg_generators k z
  rwa [Cardinal.mk_fin] at ht

end Septic.Torus
