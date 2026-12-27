import Septic.ProjectivePair

/-! Записка 44, §1. Стрелка степени не выше двух на семи метках.
На отмеченных точках знаменатель не может обращаться в нуль. -/
namespace Septic
variable {M : Type} [Field M] {t x y : Label → M}

def QuadMap (t x : Label → M) : Prop :=
  ∃ a b c d e f : M, (∀ i, d*t i^2+e*t i+f ≠ 0) ∧
    ∀ i, (d*t i^2+e*t i+f)*x i = a*t i^2+b*t i+c

theorem QuadMap.post (h : QuadMap t x) (g : ProjectivePair x y) : QuadMap t y := by
  obtain ⟨a,b,c,d,e,f,hn,he⟩ := h
  obtain ⟨u,v,w,z,hd,hg⟩ := g
  refine ⟨u*a+v*d,u*b+v*e,u*c+v*f,w*a+z*d,w*b+z*e,w*c+z*f,fun i => ?_,fun i => ?_⟩
  · convert mul_ne_zero (hn i) (hg.finite hd i) using 1
    linear_combination -w*he i
  · linear_combination (d*t i^2+e*t i+f)*hg i + (u-w*y i)*he i

theorem QuadMap.pre (h : QuadMap x y) (g : ProjectivePair t x) : QuadMap t y := by
  obtain ⟨a,b,c,d,e,f,hn,he⟩ := h
  obtain ⟨u,v,w,z,hd,hg⟩ := g
  let A (a b c : M) := a*u^2+b*u*w+c*w^2
  let B (a b c : M) := 2*a*u*v+b*(u*z+v*w)+2*c*w*z
  let C (a b c : M) := a*v^2+b*v*z+c*z^2
  have hh (i : Label) (a b c : M) :
      A a b c*t i^2 + B a b c*t i + C a b c =
      (w*t i+z)^2*(a*x i^2+b*x i+c) := by
    have hu : (w*t i+z)^2*(a*x i^2+b*x i+c) =
        a*((w*t i+z)*x i)^2+b*((w*t i+z)*x i)*(w*t i+z)+c*(w*t i+z)^2 := by ring
    rw [hu,hg i]
    unfold A B C
    ring
  refine ⟨A a b c,B a b c,C a b c,A d e f,B d e f,C d e f,fun i => ?_,fun i => ?_⟩
  · rw [hh]
    exact mul_ne_zero (pow_ne_zero _ (hg.finite hd i)) (hn i)
  · rw [hh,hh,mul_assoc,he i]

theorem QuadMap.square (t : Label → M) : QuadMap t (fun i => t i^2) := by
  exact ⟨1,0,0,0,0,1,by simp,by simp⟩

end Septic
