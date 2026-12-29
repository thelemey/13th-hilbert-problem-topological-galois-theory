import Septic.BranchTest

/-! Записка 51. Переход от исходной нормировки R к четырём линейным множителям. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}

variable {D : F} {Z T : Label → M} {r : M}

theorem factor_formula (h : B.On X T) (t : F) (i : Label) :
    factor B t (X i) = (algebraMap F M B.c*X i+algebraMap F M B.e)*
      (T i-algebraMap F M t) := by
  simp only [factor,linearValue,slope,offset,map_mul,map_sub]
  have he : (algebraMap F M B.c*X i+algebraMap F M B.e)*T i =
      algebraMap F M B.a*X i+algebraMap F M B.b := h i
  linear_combination -he

theorem branch_equation (h : B.On X T) (hx : ∀ i, Transcendental F (X i))
    (hs : D*s^2 = 1) (hz : ∀ i, (1-algebraMap F M D*T i^2)*Z i = 1-T i^2) :
    branchVal B s ∘ X = Z := by
  funext i
  have he : algebraMap F M D * algebraMap F M s^2 = 1 := by
    rw [← map_pow,← map_mul,hs,map_one]
  rw [Function.comp_apply,branchVal,div_eq_iff (mul_ne_zero
    (factor_nonzero B s (hx i)) (factor_nonzero B (-s) (hx i)))]
  simp only [factor_formula h,map_one,map_neg,map_pow]
  let L := algebraMap F M B.c*X i+algebraMap F M B.e
  linear_combination L^2*((algebraMap F M s)^2*(hz i) + (T i)^2*Z i*he)

theorem common_square (hr : r ≠ 0)
    (ht : ∀ i, T i^2 = r*Z i) : SquareRatios Z := by
  intro i
  refine ⟨T i/T 0,?_⟩
  rw [← sq,div_pow,ht,ht,mul_div_mul_left _ _ hr]

theorem test_equation [CharZero F] [IsAlgClosed F] (hd : Transcendental k D)
    (hx : ∀ i, Transcendental F (X i)) (h : Hamilton X) (hp : ∏ i, X i = -1)
    (he : B.On X T) (hz : ∀ i, (1-algebraMap F M D*T i^2)*Z i = 1-T i^2)
    (hr : SquareRatios Z) (i : Label) :
    ∃ s : F, D*s^2 = 1 ∧ Transcendental k s ∧
      (supportFour B s).card = 4 ∧ Located X i (supportFour B s) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq D⁻¹ (by decide : 0 < 2)
  have he' : D*s^2 = 1 := by rw [hs,mul_inv_cancel₀ (regular_of_trans hd).nz]
  have ht : Transcendental k s := by
    intro ha
    apply hd
    rw [← IsAlgebraic.inv_iff,← hs,sq]
    exact ha.mul ha
  exact ⟨s,he',ht,branch_test ht hx h hp (by rw [branch_equation he hx he' hz];exact hr) i⟩

end Septic.Parameters
