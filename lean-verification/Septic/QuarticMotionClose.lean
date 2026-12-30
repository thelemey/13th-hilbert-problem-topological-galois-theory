import Septic.QuarticMotionJet

/-! Записка 62. §7. Совпадение значений и первых приращений при подстановке. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {x' y' : M}

structure Close (V : ValuationSubring M) (c x y : M) : Prop where
  same : ∃ t, Reduces V x t ∧ Reduces V y t
  diff : Reduces V (c * (x-y)) 0

namespace Close

theorem refl (h : Reduces V x u) (c : M) : Close V c x x :=
  ⟨⟨u,h,h⟩,by rw [sub_self,mul_zero];exact Reduces.zero V⟩

theorem jet (h : Close V c x y) (hx : Jet r c x a u) : Jet r c y a u := by
  obtain ⟨t,ht,hy⟩ := h.same
  refine ⟨ht.unique hx.value ▸ hy,?_⟩
  have he := hx.slope.sub h.diff
  rw [← mul_sub,sub_sub_sub_cancel_left,sub_zero] at he
  exact he

theorem sub (h : Close V c x y) (g : Close V c x' y') : Close V c (x-x') (y-y') := by
  obtain ⟨t,hx,hy⟩ := h.same
  obtain ⟨t',hx',hy'⟩ := g.same
  refine ⟨⟨_,hx.sub hx',hy.sub hy'⟩,?_⟩
  rw [sub_sub_sub_comm,mul_sub]
  simpa only [sub_zero] using h.diff.sub g.diff

theorem mul (h : Close V c x y) (g : Close V c x' y') : Close V c (x*x') (y*y') := by
  obtain ⟨t,hx,hy⟩ := h.same
  obtain ⟨t',hx',hy'⟩ := g.same
  refine ⟨⟨_,hx.mul hx',hy.mul hy'⟩,?_⟩
  have he := (h.diff.mul hx').add (hy.mul g.diff)
  rw [zero_mul,mul_zero,add_zero] at he
  convert he using 1
  ring

theorem inv (h : Close V c x y) (hx : Reduces V x u) (hu : u ≠ 0) : Close V c x⁻¹ y⁻¹ := by
  obtain ⟨t,ht,hy⟩ := h.same
  rw [ht.unique hx] at hy
  refine ⟨⟨_,hx.inv hu,hy.inv hu⟩,?_⟩
  have he := (Reduces.zero V).sub (h.diff.div (hx.mul hy) (mul_ne_zero hu hu))
  rw [zero_div,sub_zero] at he
  have h₁ := hx.ne_zero hu
  have h₂ := hy.ne_zero hu
  convert he using 1
  field_simp
  ring

end Close

end Septic.QuarticMotion
