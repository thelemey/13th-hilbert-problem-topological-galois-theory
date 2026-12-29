import Septic.PencilCubic

/-! Записка 55. §2, (3). Разложение вспомогательной кубики и норма квадратичного остатка. Корни кубики могут повторяться. -/
namespace Septic.HasseWitt
variable {R : Type} [CommRing R]

open Polynomial

def cubic (b c d x : R) := x^3+b*x^2+c*x+d

def tripleNorm (s p q A B C : R) :=
  C^3 + B*C^2*s + A*C^2*(s^2-2*p) + B^2*C*p +
    A*B*C*(s*p-3*q) + A^2*C*(p^2-2*s*q) + B^3*q +
      A*B^2*s*q + A^2*B*p*q + A^3*q^2

set_option maxHeartbeats 900000 in
theorem triple_product (u v w A B C : R) :
    (A*u^2+B*u+C)*(A*v^2+B*v+C)*(A*w^2+B*w+C) =
      tripleNorm (u+v+w) (u*v+u*w+v*w) (u*v*w) A B C := by
  unfold tripleNorm
  ring

theorem cubic_split {F : Type} [Field F] [IsAlgClosed F] (b c d : F) :
    ∃ u v w : F, u+v+w = -b ∧ u*v+u*w+v*w = c ∧ u*v*w = -d := by
  obtain ⟨u,hu⟩ := cubic_root (F:=F) b c d
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hu
  let p := X^2 + C (b+u)*X + C (c+u*(b+u))
  have hd : p.natDegree = 2 := by unfold p;compute_degree!
  have hn : p.degree ≠ 0 := by
    intro he
    rw [natDegree_eq_of_degree_eq_some he] at hd
    contradiction
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_aeval_eq_zero F p hn
  simp [p] at hv
  refine ⟨u,v,-b-u-v,by ring,?_,?_⟩
  · linear_combination -hv
  · linear_combination hu - u*hv

theorem cubic_factor {u v w b c d : R} (hs : u+v+w = -b) (hp : u*v+u*w+v*w = c)
    (hq : u*v*w = -d) (x : R) : cubic b c d x = (x-u)*(x-v)*(x-w) := by
  unfold cubic
  linear_combination x^2*hs - x*hp + hq

end Septic.HasseWitt
