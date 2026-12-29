import Septic.NinetyGenus
import Septic.DegreeZero

/-! Записка 52. Дивизор D₂+D₄−5D₇, его степень и инвариантность. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

namespace Layers

variable (B : Layers l s)

noncomputable def support : Finset (Valuation M ℤᵐ⁰) := B.two ∪ B.four ∪ B.seven

noncomputable def coeff (v : Valuation M ℤᵐ⁰) : ℤ :=
  (if v ∈ B.two then 1 else 0) + (if v ∈ B.four then 1 else 0) -
    (if v ∈ B.seven then 5 else 0)

theorem supported : Pic.Support k B.coeff B.support := by
  constructor
  · intro v hv
    rcases mem_union.mp hv with hu | hu
    · rcases mem_union.mp hu with hm|hm
      · exact ((B.two_mem v).mp hm).1
      exact ((B.four_mem v).mp hm).1
    exact ((B.seven_mem v).mp hu).1
  intro v hv
  by_contra hn
  simp only [support,mem_union,not_or] at hn
  exact hv (by simp [coeff,hn.1.1,hn.1.2,hn.2])

theorem degree : ∑ v ∈ B.support, B.coeff v = 90 := by
  have hh (T : Finset (Valuation M ℤᵐ⁰)) (ht : T ⊆ B.support) (n : ℤ) :
      ∑ v ∈ B.support, (if v ∈ T then n else 0) = (T.card : ℤ)*n := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,sum_const,nsmul_eq_mul]
  simp only [coeff,sum_sub_distrib,sum_add_distrib]
  rw [hh B.two (subset_union_left.trans subset_union_left),
    hh B.four (subset_union_right.trans subset_union_left),hh B.seven subset_union_right,
    B.two_card,B.four_card,B.seven_card]
  norm_num

theorem finite_stable {a : k} {T : Finset (Valuation M ℤᵐ⁰)} (ht : FiniteLayer s a T)
    (g : M ≃ₐ[k⟮s⟯] M) (w : Place k M) : (g • w).val ∈ T ↔ w.val ∈ T := by
  have hc : g.symm (algebraMap k M a) = algebraMap k M a :=
    g.symm.commutes (⟨_,k⟮s⟯.algebraMap_mem a⟩ : k⟮s⟯)
  rw [ht,ht,and_iff_right (g • w).property,and_iff_right w.property,action_value,
    map_sub,hc,fixes g.symm]

theorem invariant_coeff (g : M ≃ₐ[k⟮s⟯] M) (w : Place k M) :
    B.coeff (g • w).val = B.coeff w.val := by
  have hs : (g • w).val ∈ B.seven ↔ w.val ∈ B.seven := by
    rw [B.seven_mem,B.seven_mem,and_iff_right (g • w).property,and_iff_right w.property,
      placeOrder,action_value,fixes g.symm,placeOrder]
  simp only [coeff,finite_stable B.two_mem g w,finite_stable B.four_mem g w,hs]

end Layers

end Septic.Ninety
