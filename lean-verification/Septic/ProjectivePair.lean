import Septic.HamiltonPole

/-! Записка 44. Уравнение графика проективного преобразования
в аффинных картах. Его замыкание допускает ненулевую матрицу ранга один. -/
namespace Septic
variable {M : Type} [Field M] {t x y : Label → M}

def GraphEq (t x : Label → M) (a b c d : M) : Prop :=
  ∀ i, (c*t i+d)*x i = a*t i+b

def ProjectivePair (t x : Label → M) : Prop :=
  ∃ a b c d, a*d-b*c ≠ 0 ∧ GraphEq t x a b c d

def WeakPair (t x : Label → M) : Prop :=
  ∃ a b c d, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ GraphEq t x a b c d

theorem GraphEq.finite {a b c d : M} (h : GraphEq t x a b c d) (hd : a*d-b*c ≠ 0)
    (i : Label) : c*t i+d ≠ 0 := by
  intro hn
  apply hd
  linear_combination c*(h i) + (a-c*x i)*hn

theorem ProjectivePair.fraction {a b c d : M} (hd : a*d-b*c ≠ 0) (hn : ∀ i, c*t i+d ≠ 0)
    (h : ∀ i, x i = fractional a b c d (t i)) : ProjectivePair t x := by
  refine ⟨a,b,c,d,hd,fun i => ?_⟩
  rw [mul_comm]
  exact (eq_div_iff (hn i)).mp (h i)

theorem ProjectivePair.symm (h : ProjectivePair t x) : ProjectivePair x t := by
  obtain ⟨a,b,c,d,hd,h⟩ := h
  refine ⟨d,-b,-c,a,by rw [neg_mul_neg,mul_comm d]; exact hd,fun i => ?_⟩
  linear_combination -(h i)

theorem ProjectivePair.trans (h : ProjectivePair t x) (h' : ProjectivePair x y) :
    ProjectivePair t y := by
  obtain ⟨a,b,c,d,hd,h⟩ := h
  obtain ⟨u,v,w,z,hz,h'⟩ := h'
  refine ⟨u*a+v*c,u*b+v*d,w*a+z*c,w*b+z*d,?_,fun i => ?_⟩
  · convert mul_ne_zero hd hz using 1
    ring
  · linear_combination (c*t i+d)*(h' i) + (u-w*y i)*(h i)

theorem ProjectivePair.hamiltonian (h : ProjectivePair t x) (hx : Hamilton x) :
    Hamiltonian t := by
  obtain ⟨a,b,c,d,hd,h⟩ := h
  refine ⟨pole c d,a,b,c,d,hd,h.finite hd,?_,rfl⟩
  have he : fractional a b c d ∘ t = x := by
    funext i
    exact (div_eq_iff (h.finite hd i)).mpr ((h i).symm.trans (mul_comm _ _))
  rwa [he]

theorem ProjectivePair.weak (h : ProjectivePair t x) : WeakPair t x := by
  obtain ⟨a,b,c,d,hd,h⟩ := h
  refine ⟨a,b,c,d,?_,h⟩
  by_contra! hz
  simp [hz.1,hz.2.1] at hd

end Septic
