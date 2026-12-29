import Septic.HasseBranchPowerDet
import Septic.HasseBranchInvariantWedge

/-! Записка 55. §4. Порядок определителя Вандермонда в точке с единственной простой коллизией. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch
open Matrix
variable {x : Label → k⟦X⟧}
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

structure Simple (x : Label → k⟦X⟧) : Prop where
  swap : ∀ i, rescale (-1:k) (x i) = x (Equiv.swap 1 2 i)
  collision : ∃ u, IsUnit u ∧ x 2 - x 1 = X * u
  separate : ∀ i j, i < j → (i ≠ 1 ∨ j ≠ 2) → constantCoeff (x j) ≠ constantCoeff (x i)

theorem Simple.unit (h : Simple x) (i j : Label) (hij : i < j) (hn : i ≠ 1 ∨ j ≠ 2) :
    IsUnit (x j - x i) := by
  rw [isUnit_iff_constantCoeff,map_sub,isUnit_iff_ne_zero,sub_ne_zero]
  exact h.separate i j hij hn

theorem Simple.vandermonde (h : Simple x) :
    ∃ u, IsUnit u ∧ (Matrix.vandermonde x).det = X * u := by
  let row : Label → k⟦X⟧ := fun i => ∏ j ∈ Ioi i, (x j - x i)
  have hr : IsUnit (∏ i ∈ univ.erase 1, row i) := by
    refine IsUnit.prod_iff.mpr fun i hi => IsUnit.prod_iff.mpr fun j hj => ?_
    exact h.unit i j (mem_Ioi.mp hj) (.inl (mem_erase.mp hi).1)
  have hc : IsUnit (∏ j ∈ (Ioi (1 : Label)).erase 2, (x j - x 1)) := by
    refine IsUnit.prod_iff.mpr fun j hj => ?_
    exact h.unit 1 j (mem_Ioi.mp (mem_erase.mp hj).2) (.inr (mem_erase.mp hj).1)
  obtain ⟨u,hu,he⟩ := h.collision
  refine ⟨_,(hu.mul hc).mul hr,?_⟩
  rw [det_vandermonde]
  change ∏ i, row i = _
  rw [← mul_prod_erase _ row (mem_univ 1)]
  have he' : row 1 = (x 2 - x 1) * ∏ j ∈ (Ioi (1 : Label)).erase 2, (x j - x 1) :=
    (mul_prod_erase _ (fun j => x j - x 1) (mem_Ioi.mpr (by decide : (1:Label) < 2))).symm
  simp only [he',he,mul_assoc]

variable [CharP k 17]

theorem half_exists (k : Type) [Field k] [CharP k 17] : ∃ d : k⟦X⟧, 2*d = 1 := by
  have hh : IsUnit (2 : k⟦X⟧) := by
    rw [isUnit_iff_constantCoeff,map_ofNat,isUnit_iff_ne_zero]
    exact two_unit k
  exact hh.exists_right_inv

theorem Simple.reduced_det (h : Simple x) : ∃ u, IsUnit u ∧ (reduced x).det = X * u := by
  obtain ⟨d,hd⟩ := half_exists k
  obtain ⟨u,hu,he⟩ := h.vandermonde
  exact ⟨_,(adapt_unit hd).mul hu,by rw [determinant,he,mul_left_comm]⟩


end Branch

end Septic.HasseWitt
