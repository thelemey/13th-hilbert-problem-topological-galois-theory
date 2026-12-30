import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-! Записка 48, §2. Нормировка в доказательстве достаточности.
В качестве W можно взять произвольное E-подпространство поля A. -/
namespace Septic.SignInverse

variable {E A : Type} [Field E] [Field A] [Algebra E A]
    {h z : A} {γ : E}

theorem divide (hn : h ≠ 0) (hz : z ≠ 0) (hs : h^2 = algebraMap E A γ * z) :
    h / z = γ • h⁻¹ := by
  rw [Algebra.smul_def,← div_eq_mul_inv]
  apply (div_eq_div_iff hz hn).mpr
  rw [← pow_two,hs]

theorem corrected (hn : h ≠ 0) (hz : z ≠ 0) (hg : γ ≠ 0)
    (hs : h^2 = algebraMap E A γ * z) :
    h⁻¹ = γ⁻¹ • (h / z) := by
  rw [divide hn hz hs,inv_smul_smul₀ hg]

theorem printed_iff (hn : h ≠ 0) (hz : z ≠ 0) (hs : h^2 = algebraMap E A γ * z) :
    h⁻¹ = γ • (h / z) ↔ γ^2 = 1 := by
  rw [divide hn hz hs,smul_smul,← pow_two,Algebra.smul_def]
  constructor
  · intro he
    apply (algebraMap E A).injective
    rw [map_one]
    apply mul_right_cancel₀ (inv_ne_zero hn)
    rw [one_mul]
    exact he.symm
  intro he
  rw [he,map_one,one_mul]

/-- Членство h в zW записано в форме mem_timesSpan. -/
theorem inverse_mem (W : Submodule E A) (hn : h ≠ 0) (hz : z ≠ 0)
    (hg : γ ≠ 0) (hs : h^2 = algebraMap E A γ * z)
    (hw : ∃ w ∈ W, z*w = h) : h⁻¹ ∈ W := by
  obtain ⟨w,hw,he⟩ := hw
  have he' : h / z = w := by rw [← he,mul_comm z w,mul_div_cancel_right₀ _ hz]
  rw [corrected hn hz hg hs,he']
  exact W.smul_mem _ hw

end Septic.SignInverse
