import Septic.SpeedColumns

/-! Записка 48, §4. Знакопеременные максимальные миноры
прямоугольной матрицы с одной лишней колонкой. -/
namespace Septic
open Matrix Module
variable {E : Type} [Field E] {n : ℕ}

def borders (B : Matrix (Fin n) (Fin (n+1)) E) (r : Fin (n+1) → E) :
    Matrix (Fin (n+1)) (Fin (n+1)) E := Matrix.of (Fin.cons r (fun i => B i))

noncomputable def maximalVector (B : Matrix (Fin n) (Fin (n+1)) E) (i : Fin (n+1)) : E :=
  (-1)^i.val * (B.submatrix id i.succAbove).det

theorem border_column (B : Matrix (Fin n) (Fin (n+1)) E) (r : Fin (n+1) → E) (i) :
    (borders B r).adjugate i 0 = maximalVector B i := by
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.val_zero,Nat.zero_add,Fin.succAbove_zero]
  unfold maximalVector
  congr 2

theorem maximalVector_kernel (B : Matrix (Fin n) (Fin (n+1)) E) :
    B.mulVec (maximalVector B) = 0 := by
  funext i
  have he := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) E => A i.succ 0)
    (Matrix.mul_adjugate (borders B 0))
  simp only [Matrix.mul_apply,border_column,Matrix.smul_apply,
    Matrix.one_apply_ne (Fin.succ_ne_zero i),smul_zero] at he
  simpa [borders,mulVec,dotProduct] using he

theorem border_invertible {B : Matrix (Fin n) (Fin (n+1)) E}
    (h : Function.Surjective B.mulVec) :
    ∃ r, (borders B r).det ≠ 0 := by
  have hk : LinearMap.ker B.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hx' : B.mulVec x = 0 := hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change x i ≠ 0 at hi
  let r : Fin (n+1) → E := Pi.single i (1:E)
  refine ⟨r,isUnit_iff_ne_zero.mp ((borders B r).isUnit_iff_isUnit_det.mp
    (mulVec_surjective_iff_isUnit.mp ?_))⟩
  intro v
  obtain ⟨y,hy⟩ := h (v ∘ Fin.succ)
  let a := (v 0-y i)/x i
  refine ⟨y+a • x,?_⟩
  funext j
  cases j using Fin.cases with
  | zero =>
    change r ⬝ᵥ (y+a • x) = v 0
    simp [r,a,div_mul_cancel₀ _ hi]
  | succ j =>
    have he : B.mulVec (y+a • x) = v ∘ Fin.succ := by
      rw [mulVec_add,mulVec_smul,hx',smul_zero,add_zero,hy]
    simpa [borders,mulVec] using congrFun he j

theorem maximalVector_ne {B : Matrix (Fin n) (Fin (n+1)) E}
    (h : Function.Surjective B.mulVec) : maximalVector B ≠ 0 := by
  obtain ⟨r,hr⟩ := border_invertible h
  intro hz
  apply hr
  rw [det_eq_sum_mul_adjugate_row _ 0]
  simp [border_column,hz]

end Septic
