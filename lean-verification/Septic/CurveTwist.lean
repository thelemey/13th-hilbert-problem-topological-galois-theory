import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Записка 49, §4. Явная модель над полем модуля и квадрат
масштаба любого изоморфизма, сохраняющего отмеченный нуль. -/
namespace Septic.Twist
open WeierstrassCurve
variable {F M : Type} [Field F] [Field M]
noncomputable section

def short (u : F) : WeierstrassCurve F := ⟨0,0,0,3*u,2*u⟩

def model (j : F) := short (j/(1728-j))

theorem short_delta (u : F) : (short u).Δ = -1728*u^2*(u+1) := by
  simp only [short,Δ,b₂,b₄,b₆,b₈]
  ring

theorem short_c4 (u : F) : (short u).c₄ = -144*u := by
  simp only [short,c₄,b₂,b₄]
  ring

theorem short_c6 (u : F) : (short u).c₆ = -1728*u := by
  simp only [short,c₆,b₂,b₄,b₆]
  ring

theorem base_model [Algebra F M] (z : F) :
    (model z).baseChange M = model (algebraMap F M z) := by
  simp [model,short,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]

variable [CharZero F] {z : F}

theorem model_elliptic (hz : z ≠ 0) (hn : z ≠ 1728) : (model z).IsElliptic := by
  have hh := sub_ne_zero.mpr (Ne.symm hn)
  have he : z/(1728-z) + 1 = 1728/(1728-z) := by field_simp; ring
  constructor
  rw [model,short_delta,he]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (div_ne_zero hz hh)))
    (div_ne_zero (by norm_num) hh))

omit [CharZero F] in
theorem model_j (hn : z ≠ 1728) [(model z).IsElliptic] : (model z).j = z := by
  have hh := sub_ne_zero.mpr (Ne.symm hn)
  apply mul_right_cancel₀ (show (model z).Δ ≠ 0 from (model z).isUnit_Δ.ne_zero)
  rw [j,← coe_Δ',mul_right_comm,Units.inv_mul,one_mul,coe_Δ']
  change (short _).c₄^3 = z * (short _).Δ
  rw [short_c4,short_delta]
  field_simp
  ring

theorem model_c6 (hz : z ≠ 0) (hn : z ≠ 1728) : (model z).c₆ ≠ 0 := by
  rw [model,short_c6]
  exact mul_ne_zero (by norm_num) (div_ne_zero hz (sub_ne_zero.mpr (Ne.symm hn)))

variable [Algebra F M] (W : WeierstrassCurve F) [W.IsElliptic]

def ratio (W : WeierstrassCurve F) [W.IsElliptic] : F :=
  (W.c₆*(model W.j).c₄)/(W.c₄*(model W.j).c₆)

theorem scale_square (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728)
    {C : VariableChange M} (h : C • W.baseChange M = (model W.j).baseChange M) :
    (C.u : M)^2 = algebraMap F M (ratio W) := by
  have h4 : W.c₄ ≠ 0 := fun e => h₀ (W.j_eq_zero e)
  have hn := mul_ne_zero h4 (model_c6 h₀ h₁)
  rw [ratio,map_div₀,eq_div_iff ((map_ne_zero_iff _ (algebraMap F M).injective).mpr hn),
    map_mul,map_mul,← map_c₄,← map_c₆,← map_c₆,← map_c₄]
  unfold WeierstrassCurve.baseChange at h
  rw [← h,variableChange_c₆,variableChange_c₄,Units.val_inv_eq_inv_val]
  have hu := C.u.ne_zero
  field_simp

omit [CharZero F] in
theorem exists_change [IsSepClosed M] (h₁ : W.j ≠ 1728) [(model W.j).IsElliptic] :
    ∃ C : VariableChange M, C • W.baseChange M = (model W.j).baseChange M := by
  apply exists_variableChange_of_j_eq
  unfold WeierstrassCurve.baseChange
  rw [map_j,map_j,model_j h₁]

end
end Septic.Twist
