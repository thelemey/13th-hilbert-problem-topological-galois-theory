import Septic.RightDefinition

/-! Записка 50. После разметки осей у квадрата масштаба есть не более двух сопряжённых. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter

theorem scale_graph {s : M} (h : RightChoice k z t d r) (g : RightChoice k w u e v)
    (hw : ∀ i, w i = s*z i) :
    GraphEq (squared t) (squared u) (v*(s-d)) (r*v*(1-s)) (s*e-d) (r*(1-s*e)) := by
  intro i
  have hh := g.values i
  rw [hw] at hh
  linear_combination (r-d*squared t i)*hh - s*(v-e*squared u i)*h.values i

theorem two_scales [CharZero k] [CharZero M] [IsAlgClosed M] {s : M}
    (h : RightChoice k z t d r) (g : RightChoice k w u e v)
    (hi : Function.Injective z) (hr : 3 ≤ crossRank k z)
    (hs : s ≠ 0) (hw : ∀ i, w i = s*z i) : s = 1 ∨ s = d := by
  have hm : ProjectivePair z w := by
    refine ⟨s,0,0,1,by simpa,fun i => ?_⟩
    simp [hw]
  have hg := g.arrow.post hm.symm
  have hu := g.inj (hm.injective hi)
  obtain ⟨a,b,c,f,hd,hf⟩ := unique_source (h.inj hi) hu hi h.arrow hg h.rank g.rank hr h.free
  have hn : v*(s-d)*(r*(1-s*e)) - r*v*(1-s)*(s*e-d) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (mul_ne_zero h.scale g.scale) hs)
      (mul_ne_zero (sub_ne_zero.mpr h.regular.symm) (sub_ne_zero.mpr g.regular.symm)) using 1
    ring
  rcases square_axes (h.inj hi) hd hf hn (scale_graph h g hw) with h'|h'
  · exact .inl (sub_eq_zero.mp ((mul_eq_zero.mp h'.2.2.1).resolve_left
      (mul_ne_zero h.scale g.scale))).symm
  exact .inr (sub_eq_zero.mp ((mul_eq_zero.mp h'.2.2.1).resolve_left g.scale))

end Septic.Descent
