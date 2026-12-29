import Septic.FrobeniusGenerator
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! Записка 54. §§4–5. Всякая функция вне семнадцатых степеней задаёт сепарабельное накрытие прямой. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}

theorem powers_le (A : IntermediateField k R) : powers A ≤ A := by
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_powers.mp ht
  exact pow_mem hy _

theorem relative_p_rank (h : CurveField k R) (hx : x ∉ pBase k R)
    (A : IntermediateField k R) (hf : 0 < finrank A R) :
    extensionDegree (powers A) A = 17 := by
  have he := degree_mul (powers_le A) (show A ≤ ⊤ from le_top)
  have ht := degree_mul (powers_mono (show A ≤ ⊤ from le_top)) le_top
  rw [powers_degree (show A ≤ ⊤ from le_top),degree_to_top,degree_to_top,rank_seventeen h (outside hx)] at ht
  rw [degree_to_top,← ht,mul_comm (finrank A R)] at he
  exact Nat.eq_of_mul_eq_mul_right hf he

theorem extract_in_subfield (h : CurveField k R) (hx : x ∉ pBase k R)
    (ha : x ∈ A) (hf : 0 < finrank A R) (hy : y^17 ∈ A) : y ∈ A := by
  by_contra hn
  have hh : y^17 ∉ powers A := by
    intro ht
    obtain ⟨z,hz,he⟩ := mem_powers.mp ht
    exact hn (power_inj he ▸ hz)
  have hm := enlarge_le (powers_le A) hy
  have hd := degree_mul (le_enlarge (powers A) (y^17)) hm
  rw [relative_p_rank h hx A hf] at hd
  have hc : extensionDegree (powers A) (enlarge (powers A) (y^17)) = 17 := by
    rw [enlarge,degree_restrict]
    exact simple_p (mem_powers.mpr ⟨_,hy,rfl⟩) hh
  rw [hc] at hd
  have he := eq_of_degree_one hm (by omega)
  have hl : A ≤ pBase k R := he ▸ enlarge_le (powers_mono le_top) (power_mem k y)
  exact hx (hl ha)

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem separating (h : CurveField k R) (hx : x ∉ pBase k R) :
    Algebra.IsSeparable k⟮x⟯ R := by
  letI := finite_parameter h.fg h.trdeg (outside hx)
  let D := separableClosure k⟮x⟯ R
  let A := D.restrictScalars k
  have hf : 0 < finrank A R := show 0 < finrank D R from finrank_pos
  have ha : x ∈ A := D.algebraMap_mem (⟨x,mem_adjoin_simple_self _ _⟩ : k⟮x⟯)
  rw [← separableClosure.eq_top_iff]
  apply top_unique
  intro y _
  obtain ⟨n,b,hb⟩ := IsPurelyInseparable.pow_mem D 17 y
  have hu : y^(17^n) ∈ A := hb ▸ (show algebraMap D R b ∈ A from b.property)
  change y ∈ A
  clear hb b
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ,pow_mul] at hu
    exact ih (extract_in_subfield h hx ha hf hu)

end Septic.Frobenius
