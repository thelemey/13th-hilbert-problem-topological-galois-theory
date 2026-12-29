import Septic.CurveTwist
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 49, §4. Все коэффициенты замены определены над полем,
содержащим один масштаб u. Его квадрат уже лежит в исходном поле. -/
namespace Septic.Twist
open WeierstrassCurve
variable {F M : Type} [Field F] [Field M] [CharZero M]

theorem change_coordinates (C : VariableChange M) (W : WeierstrassCurve M) :
    let V := C • W
    let u : M := C.u
    C.r = (u^2 * V.b₂ - W.b₂) / 12 ∧
    C.s = (u * V.a₁ - W.a₁) / 2 ∧
    C.t = (u^3 * V.a₃ - W.a₃ - C.r * W.a₁) / 2 := by
  dsimp only
  rw [variableChange_b₂,variableChange_a₁,variableChange_a₃,Units.val_inv_eq_inv_val]
  have hu := C.u.ne_zero
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

variable [Algebra F M]

theorem descends (C : VariableChange M) {W V : WeierstrassCurve F}
    (h : C • W.baseChange M = V.baseChange M)
    (A : IntermediateField F M) (hu : (C.u : M) ∈ A) :
    ∃ D : VariableChange A, D.baseChange M = C := by
  have hc := change_coordinates C (W.baseChange M)
  dsimp only at hc
  rw [h] at hc
  have hr : C.r ∈ A := by
    rw [hc.1,WeierstrassCurve.baseChange,WeierstrassCurve.baseChange,map_b₂,map_b₂]
    exact A.div_mem (A.sub_mem (A.mul_mem (pow_mem hu 2) (A.algebraMap_mem V.b₂))
      (A.algebraMap_mem W.b₂)) (by norm_num)
  have hs : C.s ∈ A := by
    rw [hc.2.1]
    exact A.div_mem (A.sub_mem (A.mul_mem hu (A.algebraMap_mem V.a₁))
      (A.algebraMap_mem W.a₁)) (by norm_num)
  have ht : C.t ∈ A := by
    rw [hc.2.2]
    exact A.div_mem (A.sub_mem (A.sub_mem (A.mul_mem (pow_mem hu 3) (A.algebraMap_mem V.a₃))
      (A.algebraMap_mem W.a₃)) (A.mul_mem hr (A.algebraMap_mem W.a₁))) (by norm_num)
  let u : A := ⟨_,hu⟩
  have hn : u ≠ 0 := fun he => C.u.ne_zero (congrArg A.val he)
  refine ⟨⟨Units.mk0 u hn,⟨_,hr⟩,⟨_,hs⟩,⟨_,ht⟩⟩,?_⟩
  apply VariableChange.ext
  · exact Units.ext rfl
  all_goals rfl

variable [CharZero F] [IsAlgClosed M]

theorem one_root (M : Type) [Field M] [CharZero M] [Algebra F M] [IsAlgClosed M]
    (W : WeierstrassCurve F) [W.IsElliptic] (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728) :
    ∃ u : M, u^2 = algebraMap F M (ratio W) ∧
      ∀ A : IntermediateField F M, u ∈ A →
        ∃ D : VariableChange A, D • W.baseChange A = (model W.j).baseChange A := by
  haveI := model_elliptic h₀ h₁
  obtain ⟨C,h⟩ := exists_change (M := M) W h₁
  refine ⟨C.u,scale_square W h₀ h₁ h,fun A hu => ?_⟩
  obtain ⟨D,hD⟩ := descends C h A hu
  refine ⟨D,?_⟩
  apply WeierstrassCurve.map_injective (algebraMap A M).injective
  dsimp only
  rw [← map_variableChange]
  change D.baseChange M • (W.baseChange A).baseChange M =
    ((model W.j).baseChange A).baseChange M
  rw [hD]
  simpa only [WeierstrassCurve.baseChange,map_map,IsScalarTower.algebraMap_eq F A M] using h

end Septic.Twist
