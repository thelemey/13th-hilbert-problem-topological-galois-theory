import Septic.BranchNormalization
import Septic.BranchRank
import Septic.CollapsedPencil
import Septic.PencilParameters
import Septic.MovingRigid

/-! Записка 44, §5. Скачок ранга с не более одного до трёх заставляет
оба значения ветвления быть конечными и алгебраически независимыми.
В частности, ни одно не совпадает с отмеченной точкой. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M] [IsAlgClosed M]
    {D : IntermediateField k M} {x t : Label → M}

omit [CharZero M] in
theorem BranchSquares.independent (h : BranchSquares x t) (ht : ∀ i, t i ∈ D)
    (hd : Algebra.trdeg k D ≤ 1) (hx : 3 ≤ crossRank k x) :
    ∃ (p q : M) (y : Label → M), Transcendental D p ∧ Transcendental D⟮p⟯ q ∧
      ProjectivePair x y ∧ ∀ i, y i^2 = moving p q (t i) := by
  obtain ⟨u,v,w,z,a,b,c,d,l,he,hl,h₁,h₂⟩ := h.normalize
  let p := -b/a
  let q := -d/c
  let T := D⟮p⟯⟮q⟯
  have ha (i) : branchTerm a b (t i) ∈ T :=
    branch_mem (parameter_mem D p q (ht i)) (first_parameter_mem D p q)
  have hc (i) : branchTerm c d (t i) ∈ T :=
    branch_mem (parameter_mem D p q (ht i)) (mem_adjoin_simple_self D⟮p⟯ q)
  have hm := branch_algebraic he hl h₁ h₂
    (fun i => isAlgebraic_algebraMap (⟨_,ha i⟩ : T))
    (fun i => isAlgebraic_algebraMap (⟨_,hc i⟩ : T))
  obtain ⟨hp,hq⟩ := rank_parameters (p := p) (q := q) hd hx hm
  have hn : a ≠ 0 := by
    intro hz
    apply hp
    rw [show p = 0 by simp [p,hz]]
    exact isAlgebraic_zero
  have hn' : c ≠ 0 := by
    intro hz
    apply hq
    rw [show q = 0 by simp [q,hz]]
    exact isAlgebraic_zero
  simp only [branchTerm,if_neg hn,if_neg hn'] at h₁ h₂
  have hw (i) : w*x i+z ≠ 0 := by
    intro hz
    have hu := h₂ i
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hu
    exact mul_ne_zero (hl i) (second_pole hq (ht i)) hu.symm
  refine ⟨p,q,fractional u v w z ∘ x,hp,hq,ProjectivePair.fraction he hw (fun i => rfl),fun i => ?_⟩
  rw [Function.comp_apply,fractional,div_pow,h₁,h₂,mul_div_mul_left _ _ (hl i)]
  rfl

theorem independent_branches (h : QuadMap x t) (ht : ∀ i, t i ∈ D)
    (hi : Function.Injective t) (hd : Algebra.trdeg k D ≤ 1) (hx : 3 ≤ crossRank k x) :
    ∃ (p q : M) (y : Label → M), Transcendental D p ∧ Transcendental D⟮p⟯ q ∧
      ProjectivePair x y ∧ ∀ i, y i^2 = moving p q (t i) := by
  obtain ⟨a,b,c,d,e,f,hn,he⟩ := h
  by_cases hz : (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e) = 0
  · have hh := (pencil_of_quads hn he).collapsed hi hz
    have hr : crossRank k x = crossRank k t := by unfold crossRank crossField; rw [hh]
    have hu : crossField k t ≤ D := (crossField_le k t).trans
      (adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact ht i))
    rw [hr] at hx
    have hl := hx.trans ((trdeg_le_of_injective (inclusion hu) (inclusion hu).injective).trans hd)
    norm_num at hl
  exact (branch_squares hn he hz).independent ht hd hx

end Septic
