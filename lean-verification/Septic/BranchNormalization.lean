import Septic.BranchSquares

/-! Записка 44, §5. Нормировка двух линейных множителей сохраняет
бесконечные значения ветвления до применения оценки ранга. -/
namespace Septic
open IntermediateField
variable {M F : Type} [Field M] [Field F] {x t : Label → M}

noncomputable def branchTerm (a b y : M) : M :=
  open Classical in if a = 0 then (if b = 0 then 0 else 1) else y-(-b/a)

theorem branch_mem [Algebra F M] {T : IntermediateField F M} {a b y : M}
    (hy : y ∈ T) (hp : -b/a ∈ T) : branchTerm a b y ∈ T := by
  unfold branchTerm
  split_ifs
  · exact T.zero_mem
  · exact T.one_mem
  · exact T.sub_mem hy hp

theorem branch_factor [IsAlgClosed M] (a b : M) :
    ∃ r : M, r ≠ 0 ∧ ∀ y, r^2*(a*y+b) = branchTerm a b y := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · exact ⟨1,one_ne_zero,fun y => by simp [branchTerm,hb]⟩
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ (by decide : 0 < 2)
    refine ⟨r,fun h => inv_ne_zero hb (hr.symm.trans (by simp [h])),fun y => ?_⟩
    simp [hr,branchTerm,hb]
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 2)
  refine ⟨r,fun h => inv_ne_zero ha (hr.symm.trans (by simp [h])),fun y => ?_⟩
  rw [hr,branchTerm,if_neg ha]
  field_simp
  ring

theorem BranchSquares.normalize [IsAlgClosed M] (h : BranchSquares x t) :
    ∃ (u v w z a b c d : M) (l : Label → M), u*z-v*w ≠ 0 ∧ (∀ i, l i ≠ 0) ∧
    (∀ i, (u*x i+v)^2 = l i*branchTerm a b (t i)) ∧
    ∀ i, (w*x i+z)^2 = l i*branchTerm c d (t i) := by
  obtain ⟨u,v,w,z,a,b,c,d,l,hd,hl,h₁,h₂⟩ := h
  obtain ⟨r,hr,hr'⟩ := branch_factor a b
  obtain ⟨s,hs,hs'⟩ := branch_factor c d
  refine ⟨r*u,r*v,s*w,s*z,a,b,c,d,l,?_,hl,fun i => ?_,fun i => ?_⟩
  · convert mul_ne_zero (mul_ne_zero hr hs) hd using 1
    ring
  · rw [mul_assoc,← mul_add,mul_pow,h₁,mul_left_comm,hr']
  · rw [mul_assoc,← mul_add,mul_pow,h₂,mul_left_comm,hs']

end Septic
