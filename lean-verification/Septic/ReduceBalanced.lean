import Septic.LineMultiplicity
import Septic.IntegralCoordinates
import Septic.SquareConjugacy
import Septic.NormCombination

/-! Записка 51. Специализация уравнений семёрки и существование нуля при наличии полюса. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}

theorem reduce_balanced (h : Hamilton X) (hp : ∏ i, X i = -1)
    (hy : ∀ i, Pic.Value w (X i) (Y i)) : Hamilton Y ∧ ∏ i, Y i = -1 := by
  let V := w.val.valuationSubring
  have hh (i) : Reduces V (X i) ((Pic.constResidue w ∘ Y) i) := hy i
  refine ⟨Hamilton.of_map (Pic.constResidue w) (h.reduce hh),?_⟩
  have hu (s : Finset Label) :
      Reduces V (∏ i ∈ s, X i) (∏ i ∈ s, (Pic.constResidue w ∘ Y) i) := by
    choose z hz ht using hh
    exact ⟨∏ i ∈ s, z i,by simp only [map_prod,hz],by simp only [map_prod,ht]⟩
  have he := hu univ
  rw [hp] at he
  have hn := Pic.value_const w (-1)
  simp only [map_neg,map_one] at hn
  apply (Pic.constResidue w).injective
  rw [map_prod]
  exact he.unique hn

theorem zero_with_pole (hp : ∏ i, X i = -1) (hi : 1 < v (X i)) : ∃ j, v (X j) < 1 := by
  have hn := prod_ne_zero_iff.mp (hp.trans_ne (neg_ne_zero.mpr one_ne_zero))
  have hs := order_product (v := v) univ X hn
  rw [hp,order_of_unit v (by rw [v.map_neg,map_one])] at hs
  by_contra! h
  have he (j) : 0 ≤ -placeOrder v (X j) := by
    have hh := mt (order_pos v (hn j (mem_univ _))).mp (h j).not_gt
    omega
  have ht := single_le_sum (f:=fun j => -placeOrder v (X j))
    (fun j (_ : j ∈ univ) => he j) (mem_univ i)
  rw [sum_neg_distrib,← hs] at ht
  change -placeOrder v (X i) ≤ -0 at ht
  have hu := order_of_pole _ hi
  omega

end Septic.Parameters
