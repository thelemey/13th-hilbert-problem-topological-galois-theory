import Septic.DiagramQuadratic

/-! Записка 47, §2. Уравнение произведения при одном общем
значении ветвления. На цели отмечены три различные точки. -/
namespace Septic.DiagramDoubleGraph
variable {N : Type} [Field N]

def shift (L : Arrow N) : Arrow N where
  a := L.a-L.c
  b := L.b-L.d
  c := L.c
  d := L.d
  det := by
    intro he
    apply L.det
    linear_combination he

def num (R : Arrow N) (x : N) := R.a*x+R.b
def den (R : Arrow N) (x : N) := R.c*x+R.d
def nodeEq (R S : Arrow N) (x t : N) :=
  (num R x * den S t)^2 - (den R x * num S t)^2 = (den R x * den S t)^2

theorem no_base (R : Arrow N) {x : N} (h : den R x = 0) : num R x ≠ 0 := by
  intro he
  unfold den at h
  unfold num at he
  apply R.det
  linear_combination R.a*h - R.c*he

theorem common_pole (R S : Arrow N) {x t : N} (he : nodeEq R S x t) :
    den R x = 0 ↔ den S t = 0 := by
  unfold nodeEq at he
  constructor
  · intro hx
    rw [hx,zero_mul,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_left (no_base R hx)
  · intro ht
    rw [ht,mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at he
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_right (no_base S ht)

theorem affine_chart (R S : Arrow N) {x t : N}
    (hx : den R x ≠ 0) (ht : den S t ≠ 0) :
    nodeEq R S x t ↔ (num R x/den R x)^2 - (num S t/den S t)^2 = 1 := by
  unfold nodeEq
  field_simp

theorem infinity_chart (R S : Arrow N) {x t : N}
    (hx : num R x ≠ 0) (ht : num S t ≠ 0) :
    nodeEq R S x t ↔ (den S t/num S t)^2 - (den R x/num R x)^2 =
      (den R x/num R x)^2*(den S t/num S t)^2 := by
  unfold nodeEq
  field_simp

variable [CharZero N] [IsAlgClosed N]

/-- Нулевые дискриминанты вдоль первой, второй и разностной форм.
Общее значение соответствует второй форме. -/
theorem one_common {L : Arrow N} {p q u v : Binary N}
    (h : marked L p q) (k : marked (shift L) u v) :
    ∃ R S : Arrow N, ∀ x t,
      ev p x 1*ev v t 1 = ev q x 1*ev u t 1 ↔ nodeEq R S x t := by
  obtain ⟨R,hr⟩ := coordinates h
  obtain ⟨S,hs⟩ := coordinates k
  refine ⟨R,S,fun x t => ?_⟩
  have he :
      (L.a*L.d-L.b*L.c)*(ev p x 1*ev v t 1-ev q x 1*ev u t 1) =
      (num R x * den S t)^2 - (den R x * num S t)^2 - (den R x * den S t)^2 := by
    unfold num den
    rw [mul_pow,mul_pow,mul_pow,← (hr x).1,← (hs t).2,← (hr x).2,← (hs t).1]
    simp only [shift]
    ring
  rw [← sub_eq_zero,← mul_eq_zero_iff_left L.det,he,sub_eq_zero]
  rfl

end Septic.DiagramDoubleGraph
