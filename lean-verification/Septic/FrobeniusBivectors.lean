import Septic.FrobeniusAxes
import Septic.FrobeniusSquare

/-! Записка 54. §6. Разложение простого бивектора по проекциям семи осей. -/
namespace Septic.Frobenius
open Finset Module
open scoped Classical
variable {k : Type} [Field k]
open scoped TensorProduct
variable {E : Type} [AddCommGroup E] [Module k E]
variable [CharP k 17]

theorem two_unit (k : Type) [Field k] [CharP k 17] : (2:k) ≠ 0 := by
  change (↑(2:ℕ) : k) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff k 17]
  decide

theorem biv_expansion (u v : U k) :
    ∑ i, ∑ j, (u.val i * v.val j) • biv (axis k i) (axis k j) = biv u v := by
  have hh (i : Label) :
      ∑ j, v.val j • biv (axis k i) (axis k j) = biv (axis k i) v := by
    have h := congrArg (bivRight (axis k i)) (axis_sum v)
    simpa only [map_sum,map_smul,bivRight_apply] using h
  simp only [mul_smul,← smul_sum,hh]
  have h := congrArg (bivLeft v) (axis_sum u)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

theorem minor_expansion (u v : U k) :
    ∑ i, ∑ j, (u.val i * v.val j - u.val j * v.val i) • biv (axis k i) (axis k j) =
      (2:k) • biv u v := by
  have hd (a b : k) (w : V k) : (a-b) • w = a • w - b • w := sub_smul a b w
  simp only [hd,sum_sub_distrib,biv_expansion]
  have he : ∑ i, ∑ j, (u.val j * v.val i) • biv (axis k i) (axis k j) = biv v u := by
    simpa only [mul_comm] using biv_expansion v u
  rw [he,biv_swap u v,sub_neg_eq_add,two_smul]

noncomputable def assemble (k : Type) [Field k] [CharP k 17] [Module k E] (w : Label → Label → E) :
    E ⊗[k] V k := (2:k)⁻¹ • ∑ i, ∑ j, w i j ⊗ₜ[k] biv (axis k i) (axis k j)

theorem assemble_add (w z : Label → Label → E) :
    assemble k (w+z) = assemble k w + assemble k z := by
  simp only [assemble, Pi.add_apply,TensorProduct.add_tmul,sum_add_distrib,smul_add]

theorem assemble_simple (a : E) (u v : U k) :
    assemble k (fun i j => (u.val i * v.val j - u.val j * v.val i) • a) =
      a ⊗ₜ[k] biv u v := by
  simp only [assemble,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,minor_expansion]
  rw [TensorProduct.tmul_smul,inv_smul_smul₀ (two_unit k)]

end Septic.Frobenius
