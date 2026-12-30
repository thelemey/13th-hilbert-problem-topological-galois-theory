import Septic.MotionsLinearSection
import Septic.MotionsRealize

/-! Записка 61. §6. Любое постоянное проективное подпространство дополнительной размерности встречает образ подстановок. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
open Module Finset IntermediateField
variable {d r : ℕ} {T : Fin (r+1) → Fin n → k} {v : Fin (r+1) → M}

theorem meet (hi : Function.Injective x) (hT : IndependentClasses T) (hd : d+r+1 = n) :
    ∃ (P : M[X]) (v : Fin (r+1) → M), 0 < P.natDegree ∧ P.natDegree ≤ d ∧
      v ≠ 0 ∧ values x P = combination T v := by
  obtain ⟨⟨U,v⟩,hne,he⟩ := incidence_kernel x T hd
  let P := U.val
  have hh (i : Fin n) : eval (x i) P = combination T v i := sub_eq_zero.mp (congrFun he i)
  have hl : P.natDegree ≤ d := by
    by_cases hz : P = 0
    · rw [hz,natDegree_zero];exact Nat.zero_le _
    have ht : P ∈ degreeLT M (d+1) := U.property
    rw [mem_degreeLT,degree_eq_natDegree hz,Nat.cast_lt] at ht
    omega
  have hv : v ≠ 0 := by
    intro hz
    have hu : P = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
      · intro i
        rw [hh,hz]
        simp [combination]
      rw [Fintype.card_fin];omega
    exact hne (Prod.ext (Subtype.ext hu) hz)
  refine ⟨P,v,?_,hl,hv,funext hh⟩
  by_contra! h
  apply hv
  apply hT.extend (P.coeff 0)
  intro i
  rw [← hh]
  exact (congrArg (eval (x i)) (eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero h))).trans eval_C

theorem combination_rank (T : Fin (r+1) → Fin n → k) {j : Fin (r+1)} (hj : v j = 1) :
    rank k (combination T v) ≤ r := by
  have ht := free_entries k v (s:={j}) (by intro i hi;rw [mem_singleton.mp hi];exact Or.inr hj)
  rw [card_singleton,Nat.add_sub_cancel] at ht
  let B := adjoin k (Set.range v)
  have hh : adjoin k (Set.range (combination T v)) ≤ B := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact B.sum_mem fun l _ => by
      rw [Algebra.smul_def]
      exact mul_mem (B.algebraMap_mem _) (subset_adjoin k _ (Set.mem_range_self l))
  have he := trdeg_le_of_injective (inclusion hh) (inclusion hh).injective
  rw [← cast_rank k (combination T v),← cast_rank k v,Nat.cast_le] at he
  exact he.trans ht

end Septic.Motions
