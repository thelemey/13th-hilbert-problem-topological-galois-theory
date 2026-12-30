import Septic.QuarticMotionSupport

/-! Записка 62. §3. Явный предельный многочлен из четырёх различных значений. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}

noncomputable def factor (x : Label → M) : M[X] :=
  ∏ a ∈ univ.image x, (X - C a)

theorem factor_degree (x : Label → M) : (factor x).natDegree = (univ.image x).card :=
  natDegree_finset_prod_X_sub_C_eq_card (univ.image x) id

theorem factor_monic (x : Label → M) : (factor x).Monic := monic_prod_X_sub_C id _

theorem factor_zero (x : Label → M) (i : Label) : eval (x i) (factor x) = 0 := by
  rw [factor,eval_prod]
  exact prod_eq_zero (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (by simp)

theorem bound_card (h : ∀ i, eval (x i) P = w) (hp : 0 < P.natDegree) :
    (univ.image x).card ≤ P.natDegree := by
  have hn : P - C w ≠ 0 := ne_zero_of_natDegree_gt (by rw [natDegree_sub_C];exact hp)
  have hs : (univ.image x).val ⊆ (P - C w).roots := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_val.mp hz)
    exact (mem_roots hn).mpr (by rw [IsRoot,eval_sub,eval_C,h,sub_self])
  exact (card_le_degree_of_subset_roots hs).trans_eq natDegree_sub_C

theorem polynomial_unique (h : ∀ i, eval (x i) P = w)
    (hc : (univ.image x).card = 4) (hd : P.natDegree ≤ 4) (hm : P.coeff 4 = 1) :
    P - C w = factor x := by
  let V := P - C w - factor x
  have hv : V.natDegree ≤ 3 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i hi
    have hh := factor_degree x
    rw [hc] at hh
    unfold V
    rw [coeff_sub,coeff_sub,coeff_C,if_neg (by omega : i ≠ 0)]
    by_cases he : i = 4
    · subst i
      have hf : (factor x).coeff 4 = 1 := by rw [← hh]; exact factor_monic x
      rw [hm,hf,sub_zero,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : (factor x).natDegree < i),sub_zero,sub_zero]
  have hu : ∀ i, eval (x i) V = 0 := by
    intro i
    unfold V
    rw [eval_sub,eval_sub,h,eval_C,factor_zero,sub_self,sub_zero]
  by_contra hn
  have hs : (univ.image x).val ⊆ V.roots := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_val.mp hz)
    exact (mem_roots (show V ≠ 0 from sub_ne_zero.mpr hn)).mpr (hu i)
  have hh := card_le_degree_of_subset_roots hs
  omega

end Septic.QuarticMotion
