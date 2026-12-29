import Septic.CommonPole
import Septic.LineProducts

/-! Записка 50. Для действия порядка семь на поле рода нуль существует собственная рациональная координата. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

theorem affine_of_relation (h : LineCoord F x)
    (hl : ¬ LinearIndependent F ![(1:M),x,y]) :
    ∃ a b : F, y = algebraMap F M a*x + algebraMap F M b := by
  rw [Fintype.linearIndependent_iff] at hl
  push Not at hl
  obtain ⟨c,he,i,hi⟩ := hl
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Algebra.smul_def,mul_one] at he
  let j := algebraMap F M
  change j (c 0) + j (c 1)*x + j (c 2)*y = 0 at he
  have hn : j (c 2) ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at he
    have hu : j (c 1) = 0 := by
      by_contra ht
      apply h.ne (-c 0 / c 1)
      change x = j _
      rw [map_div₀,map_neg,eq_div_iff ht,mul_comm]
      exact eq_neg_of_add_eq_zero_right he
    rw [hu,zero_mul,add_zero] at he
    apply hi
    apply (map_eq_zero_iff j j.injective).mp
    fin_cases i
    · exact he
    · exact hu
    · exact hz
  refine ⟨-c 1/c 2,-c 0/c 2,?_⟩
  change y = j _ * x + j _
  rw [map_div₀,map_div₀,map_neg,map_neg]
  field_simp
  linear_combination he

variable [CharZero M] [IsAlgClosed F] {σ : M ≃ₐ[F] M}

theorem line_eigen (hc : CurveField F M) (hg : gapGenus F M = 0)
    (hs : σ^7 = 1) (hn : σ ≠ 1) :
    ∃ (t : M) (a : F), LineCoord F t ∧ a ≠ 1 ∧ σ t = algebraMap F M a*t := by
  obtain ⟨x,hx⟩ := line_of_zero hc hg
  obtain ⟨u,v,hu,hv,hp,hq⟩ := common_pole hc hx hs hn
  obtain ⟨a,b,he⟩ := affine_of_relation hu (shared_dependence hc hv hp hq)
  have ha : a ≠ 1 := by
    rintro rfl
    rw [map_one,one_mul] at he
    exact hu.moved σ hn (finite_shift hs b he)
  let c := b/(1-a)
  have hh : c*(1-a) = b := div_mul_cancel₀ _ (sub_ne_zero.mpr ha.symm)
  refine ⟨_,a,hu.shift c,ha,?_⟩
  rw [map_sub,σ.commutes,he]
  have hu' := congrArg (algebraMap F M) hh
  rw [map_mul,map_sub,map_one] at hu'
  linear_combination -hu'

end Septic.Descent
