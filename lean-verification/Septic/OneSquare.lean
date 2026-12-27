import Septic.MobiusArrow

/-! Записка 41, §8. Нормальная форма с одним квадратом.
Перемена t ↦ t+s²/t сводится к квадрату заменой (t-s)/(t+s). -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {E B : IntermediateField k Ω} {x y z s : Ω}

def OneSquare (E : IntermediateField k Ω) (x z : Ω) : Prop :=
  Mobius E x z ∨ ∃ t, Mobius E x t ∧ Mobius E (t^2) z

theorem OneSquare.left (h : Mobius E x y) (f : OneSquare E y z) : OneSquare E x z := by
  rcases f with hf | ⟨t,ht,hu⟩
  · exact Or.inl (h.trans hf)
  · exact Or.inr ⟨t,h.trans ht,hu⟩

theorem OneSquare.right (h : OneSquare E x y) (f : Mobius E y z) : OneSquare E x z := by
  rcases h with hf | ⟨t,ht,hu⟩
  · exact Or.inl (hf.trans f)
  · exact Or.inr ⟨t,ht,hu.trans f⟩

def AfterSquareRoot (E : IntermediateField k Ω) (x z : Ω) : Prop :=
  ∃ s : Ω, s^2 ∈ E ∧ ∀ B : IntermediateField k Ω, E ≤ B → s ∈ B → x ∉ B → OneSquare B x z

theorem OneSquare.ready (h : OneSquare E x z) : AfterSquareRoot E x z := by
  refine ⟨0,by simp,fun _ le _ _ => ?_⟩
  rcases h with hf | ⟨t,ht,hu⟩
  · exact Or.inl (hf.mono le)
  · exact Or.inr ⟨t,ht.mono le,hu.mono le⟩

theorem AfterSquareRoot.left (h : Mobius E x y) (f : AfterSquareRoot E y z) :
    AfterSquareRoot E x z := by
  obtain ⟨a,ha,hh⟩ := f
  exact ⟨a,ha,fun B le hb hx => OneSquare.left (h.mono le)
    (hh B le hb ((h.mono le).outside hx))⟩

theorem AfterSquareRoot.right (h : AfterSquareRoot E x y) (f : Mobius E y z) :
    AfterSquareRoot E x z := by
  obtain ⟨a,ha,hh⟩ := h
  exact ⟨a,ha,fun B le hb hx => (hh B le hb hx).right (f.mono le)⟩

theorem reciprocal_sum [CharZero Ω] (hs : s ∈ E) (hn : s ≠ 0) (hx : x ∉ E) :
    OneSquare E x (x+s^2/x) := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx E.zero_mem
  have hp : x+s ≠ 0 := fun h => hx ((eq_neg_of_add_eq_zero_left h).symm ▸ E.neg_mem hs)
  let t := (x-s)/(x+s)
  have he : (-1*t^2+1)*(x+s)^2 = 4*x*s := by
    unfold t
    rw [add_mul,mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hp)]
    ring
  have hd : -1*t^2+1 ≠ 0 := left_ne_zero_of_mul (he ▸
    (by exact mul_ne_zero (mul_ne_zero (by norm_num) hx0) hn : 4*x*s ≠ 0))
  have h2 : (2 : Ω)*s ∈ E := E.mul_mem (by simp) hs
  refine Or.inr ⟨t,⟨1,E.one_mem,-s,E.neg_mem hs,1,E.one_mem,s,hs,?_,?_,?_⟩,
    ⟨2*s,h2,2*s,h2,-1,E.neg_mem E.one_mem,1,E.one_mem,?_,hd,?_⟩⟩
  · convert mul_ne_zero (by norm_num : (2 : Ω) ≠ 0) hn using 1
    ring
  · simpa using hp
  · simp [t,fractional,sub_eq_add_neg]
  · convert mul_ne_zero (by norm_num : (4 : Ω) ≠ 0) hn using 1
    ring
  · rw [fractional,eq_div_iff hd]
    apply mul_right_cancel₀ (pow_ne_zero 2 hp)
    rw [mul_assoc,he]
    unfold t
    conv_rhs => rw [add_mul,mul_assoc (2*s),div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hp)]
    field_simp
    ring

end Septic
