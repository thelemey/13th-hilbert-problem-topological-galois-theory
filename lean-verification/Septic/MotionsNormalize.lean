import Septic.MotionsValues
import Septic.MotionsLost

/-! Записка 61. §2. Аффинная нормировка, поле размеченных значений, исключение двух констант. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}

noncomputable def normed (y : Fin n → M) (i j l : Fin n) : M :=
  (y l - y i) / (y j - y i)

noncomputable def normalize (x : Fin n → M) (P : M[X]) (i j : Fin n) : M[X] :=
  C ((values x P j - values x P i)⁻¹) * (P - C (values x P i))

theorem normalize_values (x : Fin n → M) (P : M[X]) (i j : Fin n) :
    values x (normalize x P i j) = normed (values x P) i j := by
  ext l
  simp only [values,normalize,eval_mul,eval_C,eval_sub,normed,div_eq_mul_inv]
  ring

theorem normalize_degree (hj : values x P j ≠ values x P i) :
    (normalize x P i j).natDegree = P.natDegree := by
  rw [normalize,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (sub_ne_zero.mpr hj))),natDegree_sub_C]

theorem two_values (hi : Function.Injective x) (hp : 0 < P.natDegree)
    (hl : P.natDegree < n) (i : Fin n) : ∃ j, values x P j ≠ values x P i := by
  by_contra! h
  have he : P - C (values x P i) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro l
      rw [eval_sub,eval_C,show eval (x l) P = values x P i from h l,sub_self]
    rw [natDegree_sub_C,Fintype.card_fin];exact hl
  have hd := congrArg natDegree he
  rw [natDegree_sub_C,natDegree_zero] at hd
  exact hp.ne' hd

open IntermediateField
variable (k)
noncomputable def affRank (y : Fin n → M) (i j : Fin n) := rank k (normed y i j)

theorem normed_field (hj : y j ≠ y i) :
    adjoin k (Set.range (normed y i j)) =
      adjoin k (Set.range (fun l : {l : Fin n // l ≠ i ∧ l ≠ j} => normed y i j l.val)) := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    by_cases h : l = i
    · rw [h,normed,sub_self,zero_div];exact zero_mem _
    by_cases h' : l = j
    · rw [h',normed,div_self (sub_ne_zero.mpr hj)];exact one_mem _
    exact subset_adjoin k _ ⟨⟨l,h,h'⟩,rfl⟩
  exact adjoin.mono _ _ _ (by rintro _ ⟨l,rfl⟩;exact ⟨l.val,rfl⟩)

theorem normed_le (y : Fin n → M) (i j : Fin n) :
    adjoin k (Set.range (normed y i j)) ≤ adjoin k (Set.range y) := by
  have hm (l : Fin n) : y l ∈ adjoin k (Set.range y) :=
    subset_adjoin k _ (Set.mem_range_self l)
  apply adjoin_le_iff.mpr
  rintro _ ⟨l,rfl⟩
  exact div_mem (sub_mem (hm l) (hm i)) (sub_mem (hm j) (hm i))

open Cardinal
theorem cast_rank {ι : Type} [Fintype ι] (y : ι → M) :
    (rank k y : Cardinal) = Algebra.trdeg k (adjoin k (Set.range y)) := by
  exact cast_toNat_of_lt_aleph0 ((trdeg_generators k y).trans_lt mk_lt_aleph0)

theorem aff_le (y : Fin n → M) (i j : Fin n) : affRank k y i j ≤ rank k y := by
  have hh := normed_le k y i j
  have ht := trdeg_le_of_injective (inclusion hh) (inclusion hh).injective
  rw [← cast_rank,← cast_rank,Nat.cast_le] at ht
  exact ht

end Septic.Motions
