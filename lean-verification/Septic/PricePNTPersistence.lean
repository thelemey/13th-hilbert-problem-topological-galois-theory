import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Записка 58. §3. Как монотонность превращает отклонение в целый интервал. -/
namespace Septic.Price
open Filter
open scoped Topology
namespace Counting
noncomputable section
open Set
variable {f : ℝ → ℝ} {a B C δ ε x y : ℝ}

open Real

theorem choose_width (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    (1+ε/2)*exp (2*δ) ≤ 1+ε ∧ (1-ε)*exp (2*δ) ≤ 1-ε/2 := by
  have hc : Continuous (fun t : ℝ => (1+ε/2)*exp (2*t)) := by fun_prop
  have hd : Continuous (fun t : ℝ => (1-ε)*exp (2*t)) := by fun_prop
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, (1+ε/2)*exp (2*t) < 1+ε :=
    hc.continuousWithinAt.eventually (Iio_mem_nhds (by simp only [mul_zero,exp_zero,mul_one];linarith))
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, (1-ε)*exp (2*t) < 1-ε/2 :=
    hd.continuousWithinAt.eventually (Iio_mem_nhds (by simp only [mul_zero,exp_zero,mul_one];linarith))
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,hv⟩ := (h₀.and (h₁.and h₂)).exists
  exact ⟨t,ht,hu.le,hv.le⟩

def Slow (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ 1+f t) ∧ Monotone (fun t => (1+f t)*exp t)

theorem Slow.compare (hf : Slow f) (h : x ≤ y) (hd : y ≤ x+2*δ) :
    1+f x ≤ (1+f y)*exp (2*δ) := by
  apply le_of_mul_le_mul_right _ (exp_pos x)
  refine (hf.2 h).trans ?_
  rw [mul_assoc,← exp_add,add_comm (2*δ)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) (hf.1 y)

theorem Slow.above (hf : Slow f) (he : ε ≤ f x)
    (hu : (1+ε/2)*exp (2*δ) ≤ 1+ε) :
    ∀ t, |x+δ-t| ≤ δ → ε/2 ≤ (1:ℝ)*f t := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have hh := hf.compare (x:=x) (y:=t) (δ:=δ) (by linarith) (by linarith)
  have he' : (1+ε/2)*exp (2*δ) ≤ (1+f t)*exp (2*δ) := by linarith
  have := le_of_mul_le_mul_right he' (exp_pos _)
  linarith

theorem Slow.below (hf : Slow f) (he : f x ≤ -ε)
    (hu : (1-ε)*exp (2*δ) ≤ 1-ε/2) :
    ∀ t, |x-δ-t| ≤ δ → ε/2 ≤ (-1:ℝ)*f t := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have hh := hf.compare (x:=t) (y:=x) (δ:=δ) (by linarith) (by linarith)
  have he' := mul_le_mul_of_nonneg_right (show 1+f x ≤ 1-ε by linarith) (exp_pos (2*δ)).le
  linarith

end

end Counting

end Septic.Price
