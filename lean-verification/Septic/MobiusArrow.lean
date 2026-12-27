import Septic.CrossRatio
import Septic.SmallStage

/-! Записка 41, §8. Дробно-линейные стрелки в общей надстройке Ω.
Знаменатели проверяются в точке вычисления. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {E B : IntermediateField k Ω} {x y z a b c d : Ω}

def Mobius (E : IntermediateField k Ω) (x z : Ω) : Prop :=
  ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E,
    a*d-b*c ≠ 0 ∧ c*x+d ≠ 0 ∧ z = fractional a b c d x

theorem Mobius.affine (ha : a ∈ E) (hb : b ∈ E) (hn : a ≠ 0) (x : Ω) :
    Mobius E x (a*x+b) :=
  ⟨a,ha,b,hb,0,E.zero_mem,1,E.one_mem,by simpa using hn,by simp,by simp [fractional]⟩

theorem Mobius.shift (hb : b ∈ E) (x : Ω) : Mobius E x (x+b) := by
  simpa only [one_mul] using Mobius.affine E.one_mem hb one_ne_zero x

theorem Mobius.refl (E : IntermediateField k Ω) (x : Ω) : Mobius E x x := by
  simpa only [add_zero] using Mobius.shift E.zero_mem x

theorem Mobius.reciprocal (E : IntermediateField k Ω) (hn : x ≠ 0) : Mobius E x x⁻¹ :=
  ⟨0,E.zero_mem,1,E.one_mem,1,E.one_mem,0,E.zero_mem,by simp,by simpa using hn,
    by simp [fractional]⟩

theorem Mobius.mono (h : Mobius E x y) (le : E ≤ B) : Mobius B x y := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn,hx,he⟩ := h
  exact ⟨a,le ha,b,le hb,c,le hc,d,le hd,hn,hx,he⟩

theorem Mobius.trans (h : Mobius E x y) (h' : Mobius E y z) : Mobius E x z := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn,hx,rfl⟩ := h
  obtain ⟨e,he,f,hf,g,hg,l,hl,hm,hy,rfl⟩ := h'
  refine ⟨e*a+f*c,E.add_mem (E.mul_mem he ha) (E.mul_mem hf hc),
    e*b+f*d,E.add_mem (E.mul_mem he hb) (E.mul_mem hf hd),
    g*a+l*c,E.add_mem (E.mul_mem hg ha) (E.mul_mem hl hc),
    g*b+l*d,E.add_mem (E.mul_mem hg hb) (E.mul_mem hl hd),?_,?_,?_⟩
  · convert mul_ne_zero hm hn using 1
    ring
  · convert mul_ne_zero hy hx using 1
    unfold fractional
    field_simp
    ring
  · have hh (u v : Ω) : u*fractional a b c d x + v =
        ((u*a+v*c)*x+(u*b+v*d))/(c*x+d) := by
      unfold fractional
      rw [eq_div_iff hx,add_mul,mul_assoc,div_mul_cancel₀ _ hx]
      ring
    unfold fractional at *
    rw [show e*((a*x+b)/(c*x+d))+f = _ from hh e f,
        show g*((a*x+b)/(c*x+d))+l = _ from hh g l,div_div_div_cancel_right₀ hx]

theorem Mobius.outside (h : Mobius E x y) (hx : x ∉ E) : y ∉ E := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn,he,hf⟩ := h
  intro hy
  have hh := (eq_div_iff he).mp hf
  have hz : y*c-a ≠ 0 := by
    intro hz
    apply hn
    linear_combination c*hh - (c*x+d)*hz
  have eq : x = (b-y*d)/(y*c-a) := by
    apply (eq_div_iff hz).mpr
    linear_combination hh
  exact hx (eq.symm ▸ E.div_mem (E.sub_mem hb (E.mul_mem hy hd)) (E.sub_mem (E.mul_mem hy hc) ha))

end Septic
