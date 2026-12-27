import Septic.OneSquare
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 41, §8. Постоянный и линейный знаменатели после
сдвига. Вырожденные случаи дают дробно-линейную функцию. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {E : IntermediateField k Ω} {x z a b c : Ω}

theorem polynomial_normal (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hz : z ∉ E) (he : z = a*x^2+b*x+c) : OneSquare E x z := by
  by_cases hn : a = 0
  · have hm : b ≠ 0 := by
      intro hh
      exact hz (by simpa [he,hn,hh] using hc)
    rw [he,hn,zero_mul,zero_add]
    exact Or.inl (Mobius.affine hb hc hm x)
  let t := b/(2*a)
  have ht : t ∈ E := E.div_mem hb (E.mul_mem (by simp) ha)
  have hh : z = a*(x+t)^2 + (c-a*t^2) := by
    rw [he]
    unfold t
    field_simp
    ring
  rw [hh]
  exact Or.inr ⟨_,Mobius.shift ht x,
    Mobius.affine ha (E.sub_mem hc (E.mul_mem ha (show t^2 ∈ E by rw [sq]; exact E.mul_mem ht ht))) hn _⟩

variable [IsAlgClosed Ω]

theorem laurent_normal (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hz : z ∉ E) (he : z = a*x+b+c/x) : AfterSquareRoot E x z := by
  by_cases hn : a = 0
  · have hm : c ≠ 0 := by
      intro hh
      exact hz (by simpa [he,hn,hh] using hb)
    have hx : x ≠ 0 := by
      intro hh
      exact hz (by simpa [he,hh] using hb)
    rw [he,hn,zero_mul,zero_add,add_comm,div_eq_mul_inv]
    exact OneSquare.ready (Or.inl ((Mobius.reciprocal E hx).trans (Mobius.affine hc hb hm _)))
  by_cases hm : c = 0
  · rw [he,hm,zero_div,add_zero]
    exact OneSquare.ready (Or.inl (Mobius.affine ha hb hn x))
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (c/a) (by decide : 0 < 2)
  have hs' : s ≠ 0 := by
    intro h
    exact (div_ne_zero hm hn) (by rw [← hs,h]; simp)
  have hh : z = a*(x+s^2/x)+b := by
    rw [he,hs,mul_add,← mul_div_assoc,mul_div_cancel₀ _ hn]
    ring
  rw [hh]
  refine ⟨s,hs.symm ▸ E.div_mem hc ha,?_⟩
  intro B le hm' hx
  exact (reciprocal_sum hm' hs' hx).right (Mobius.affine (le ha) (le hb) hn _)

end Septic
