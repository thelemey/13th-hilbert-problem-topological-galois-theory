import Septic.QuadraticMap

/-! Записка 44, §4. Координаты пучка в плоскости Грассмана
вычисляются тремя минорами матрицы из коэффициентов квадрик. -/
namespace Septic
variable {M : Type} [Field M] {x t : Label → M} {A B C : M}

def minorValue (A B C u v : M) := (u-v)*(A*u*v+B*(u+v)+C)

def Pencil (t x : Label → M) (A B C : M) : Prop :=
  ∃ w : Label → M, (∀ i, w i ≠ 0) ∧
    ∀ i j, w i*w j*(x i-x j) = minorValue A B C (t i) (t j)

theorem pencil_of_quads {a b c d e f : M} (hn : ∀ i, d*t i^2+e*t i+f ≠ 0)
    (he : ∀ i, (d*t i^2+e*t i+f)*x i = a*t i^2+b*t i+c) :
    Pencil t x (a*e-b*d) (a*f-c*d) (b*f-c*e) := by
  refine ⟨_,hn,fun i j => ?_⟩
  unfold minorValue
  linear_combination (d*t j^2+e*t j+f)*he i - (d*t i^2+e*t i+f)*he j

theorem Pencil.nonzero (h : Pencil t x A B C) (hi : Function.Injective x) :
    A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
  obtain ⟨w,hn,he⟩ := h
  by_contra! hz
  have hh := he 0 1
  simp only [minorValue,hz.1,hz.2.1,hz.2.2,zero_mul,add_zero,mul_zero] at hh
  exact mul_ne_zero (mul_ne_zero (hn 0) (hn 1))
    (sub_ne_zero.mpr (hi.ne (by decide : (0 : Label) ≠ 1))) hh

theorem Pencil.cross_formula (h : Pencil t x A B C) {l : M} (hl : l ≠ 0) (i : Label) :
    let m (i j : Label) := minorValue (A/l) (B/l) (C/l) (t i) (t j)
    normalized x i = (m i 0*m 1 2)/(m i 2*m 1 0) := by
  obtain ⟨w,hn,he⟩ := h
  let m (i j : Label) := minorValue (A/l) (B/l) (C/l) (t i) (t j)
  have hh (i j : Label) : m i j = w i*w j/l*(x i-x j) := by
    rw [div_mul_eq_mul_div,he]
    unfold m minorValue
    ring
  change _ = (m i 0*m 1 2)/(m i 2*m 1 0)
  rw [hh,hh,hh,hh,mul_mul_mul_comm,mul_mul_mul_comm (w i*w 2/l)]
  rw [show w i*w 2/l*(w 1*w 0/l) = w i*w 0/l*(w 1*w 2/l) by ring]
  rw [mul_div_mul_left _ _ (mul_ne_zero (div_ne_zero (mul_ne_zero (hn i) (hn 0)) hl)
    (div_ne_zero (mul_ne_zero (hn 1) (hn 2)) hl))]
  rfl

end Septic
