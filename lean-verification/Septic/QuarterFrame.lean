import Septic.QuarterAddition
import Septic.FiniteFrame
import Septic.RankOne

/-! Записка 49, §1. Выбор координаты на факторе по смене знака.
Одна и та же матрица над E применяется до и после сдвига. -/
namespace Septic.Quarter
open IntermediateField
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra E M]

structure Frame (E : Type) [Field E] where
  a : E
  b : E
  c : E
  e : E
  det : a*e-b*c ≠ 0

namespace Frame

def On (f : Frame E) (x y : Label → M) : Prop :=
  let j := algebraMap E M
  GraphEq x y (j f.a) (j f.b) (j f.c) (j f.e)

theorem determinant (M : Type) [Field M] [Algebra E M] (f : Frame E) :
    let j := algebraMap E M
    j f.a * j f.e - j f.b * j f.c ≠ 0 := by
  dsimp
  rw [← map_mul,← map_mul,← map_sub]
  exact (map_ne_zero_iff _ (algebraMap E M).injective).mpr f.det

variable {x y : Label → M} {f : Frame E}

theorem On.pair (h : f.On x y) : ProjectivePair x y :=
  ⟨_,_,_,_,f.determinant M,h⟩

theorem On.permutes (h : f.On x y) {π : A7 ≃* (M ≃ₐ[E] M)}
    (hx : PermutesSeven π x) : PermutesSeven π y := by
  intro g i
  have hn := GraphEq.finite (show GraphEq x y _ _ _ _ from h) (f.determinant M) (g • i)
  apply mul_left_cancel₀ hn
  have he := congrArg (π g) (show (algebraMap E M f.c*x i+algebraMap E M f.e)*y i =
    algebraMap E M f.a*x i+algebraMap E M f.b from h i)
  simp only [map_mul,map_add,AlgEquiv.commutes,hx g i] at he
  exact he.trans (h (g • i)).symm

theorem outside {π : A7 ≃* (M ≃ₐ[E] M)} (hx : PermutesSeven π x)
    (hi : Function.Injective x) (i : Label) (z : E) : x i ≠ algebraMap E M z :=
  fun he => orbit_outside π hx hi i (mem_bot.mpr ⟨z,he.symm⟩)

def reverse (f : Frame E) : Frame E :=
  ⟨f.e,-f.b,-f.c,f.a,by rw [neg_mul_neg,mul_comm f.e]; exact f.det⟩

theorem On.reverse_eq (h : f.reverse.On y x) : f.On x y := by
  intro i
  have hh := h i
  simp only [reverse,map_neg] at hh
  linear_combination -hh

theorem act (f : Frame E) {π : A7 ≃* (M ≃ₐ[E] M)} (hx : PermutesSeven π x)
    (hi : Function.Injective x) : ∃ y, f.On x y := by
  let j := algebraMap E M
  have hn (i) : j f.c*x i + j f.e ≠ 0 := by
    intro he
    by_cases hc : f.c = 0
    · have he' : f.e = 0 := by
        apply j.injective
        simpa [hc] using he
      exact f.det (by simp [hc,he'])
    apply outside hx hi i (-f.e/f.c)
    rw [map_div₀,map_neg,eq_div_iff ((map_ne_zero_iff _ j.injective).mpr hc),mul_comm]
    exact eq_neg_of_add_eq_zero_left he
  exact ⟨_,fun i => (mul_div_cancel₀ (j f.a*x i+j f.b) (hn i))⟩

variable [CharZero E]

def project (f : Frame E) {s : E} (hs : s ≠ 0) : Frame E :=
  ⟨f.e-f.b,(-f.e-f.b)*s,f.a-f.c,(f.a+f.c)*s,by
    convert mul_ne_zero (mul_ne_zero (show (2 : E) ≠ 0 by norm_num) hs) f.det using 1
    ring⟩

theorem On.project {s : E} (hs : s ≠ 0) (h : f.On x y) (hy : ∀ i, y i ≠ 1) :
    (f.project hs).On (coord (algebraMap E M s) ∘ y) x := by
  intro i
  let j := algebraMap E M
  have he := (coord_eq (b := j s) (hy i)).mp rfl
  have hh := h i
  simp only [Function.comp_apply,Frame.project,map_add,map_mul,map_sub,map_neg]
  linear_combination
    -(coord (j s) (y i) + j s) * hh - (j f.c * x i + j f.e) * he

end Frame
end Septic.Quarter
