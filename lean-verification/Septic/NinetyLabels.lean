import Septic.NinetyMonodromy

/-! Записка 52. Построение семёрки в алгебраически замкнутом надполе. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}

private theorem same_eval (t : M) (P : M[X]) : aeval t P = eval t P := rfl

theorem factor {l : M} (hi : Function.Injective z) (he : ∀ i, f l (z i) = s) :
    sevenPolynomial z = poly l s := by
  apply sub_eq_zero.mp
  apply vanishes_at_seven hi
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases h : n = 7
    · subst n
      have hh := (poly_monic l s).coeff_natDegree
      rw [poly_degree] at hh
      rw [seven_leading,hh,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [seven_degree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [poly_degree]; omega),sub_zero]
  · intro i
    rw [map_sub,same_eval _ (poly _ _),eval_poly,he,sub_self,sub_zero,sevenPolynomial,pointsPolynomial,map_prod]
    exact prod_eq_zero (mem_univ i) (by rw [map_sub,aeval_X,aeval_C]; simp)

variable [CharZero M] [IsAlgClosed M]

theorem separable (hl : Parameter l) (hs : Transcendental k s) :
    (poly (algebraMap k M l) s).Separable := by
  have hn : s ≠ 0 := fun he => hs (he.symm ▸ isAlgebraic_zero)
  have hv : s ≠ branch (algebraMap k M l) := by
    intro he
    have hh : s = algebraMap k M (branch l) := by simpa only [branch,map_div₀,map_sub,map_mul,map_ofNat] using he
    exact hs (hh.symm ▸ isAlgebraic_algebraMap (A:=M) (branch l))
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed M M _ _).mpr
  intro t
  rw [same_eval,same_eval,eval_poly]
  exact or_iff_not_imp_left.mpr fun h =>
    simple (hl.map (algebraMap k M)) hn hv (sub_eq_zero.mp (not_not.mp h))

theorem labels (hl : Parameter l) (hs : Transcendental k s) :
    ∃ z : Label → M, Function.Injective z ∧ sevenPolynomial z = poly (algebraMap k M l) s := by
  let p := poly (algebraMap k M l) s
  have hc : Fintype.card (p.rootSet M) = 7 :=
    (card_rootSet_eq_natDegree (separable hl hs) (IsAlgClosed.splits_codomain _)).trans
      (poly_degree _ _)
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hi := Subtype.val_injective.comp e.injective
  refine ⟨fun i => (e i).val,hi,factor hi fun i => ?_⟩
  have he := (mem_rootSet_of_ne (show p ≠ 0 from (poly_monic _ _).ne_zero)).mp (e i).property
  rw [same_eval] at he
  exact root_iff.mp he

end Septic.Ninety
