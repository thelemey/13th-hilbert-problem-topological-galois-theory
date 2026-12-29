import Septic.MatchTriple
import Septic.QuadraticMap

/-! Записка 50. Пять совпадений отождествляют дроби. Седьмая точка может перейти в бесконечность. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
open Quarter Polynomial

def binary (a b c x y : M) := a*x^2+b*x*y+c*y^2

theorem binary_at (a b c x y : M) :
    binary a b c (y*x) y = y^2*(a*x^2+b*x+c) := by
  unfold binary
  ring

noncomputable def binpoly (a b c : M) (X Y : M[X]) : M[X] :=
  C a*X^2+C b*X*Y+C c*Y^2

theorem eval_binpoly (a b c : M) (P Q : M[X]) (x : M) :
    (binpoly a b c P Q).eval x = binary a b c (P.eval x) (Q.eval x) := by
  simp [binpoly,binary]

variable {f : Frame M} {z : Label → M} {a b c d e g : M}

theorem extend_arrow (ht : Function.Injective t) (hs : 5 ≤ (matched f t u).card)
    (hl : QuadMap t z) (hu : ∀ i, (d*u i^2+e*u i+g)*z i = a*u i^2+b*u i+c)
    (i : Label) :
    binary d e g (f.a*t i+f.b) (f.c*t i+f.e)*z i =
      binary a b c (f.a*t i+f.b) (f.c*t i+f.e) := by
  obtain ⟨p,q,r,l,m,n,hn,he⟩ := hl
  let U := C f.a*X+C f.b
  let V := C f.c*X+C f.e
  let P := binpoly d e g U V * binpoly p q r X 1 -
    binpoly a b c U V * binpoly l m n X 1
  have hd : P.natDegree ≤ 4 := by
    unfold P U V binpoly
    compute_degree!
  have val (x : M) : P.eval x =
      binary d e g (f.a*x+f.b) (f.c*x+f.e)*(p*x^2+q*x+r) -
      binary a b c (f.a*x+f.b) (f.c*x+f.e)*(l*x^2+m*x+n) := by
    have hh (A B C : M) : binary A B C x 1 = A*x^2+B*x+C := by simp [binary]
    simp [P,U,V,eval_binpoly,hh]
  have hz : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (ht.comp (Subtype.val_injective (p := fun j => j ∈ matched f t u)))
    · intro j
      have hh := mem_matched.mp j.property
      unfold Matches at hh
      change P.eval (t j.val) = 0
      rw [val,← hh,binary_at,binary_at,← he,sub_eq_zero]
      rw [mul_mul_mul_comm,hu]
      ring
    rw [Fintype.card_coe]
    omega
  have hh := val (t i)
  rw [hz,eval_zero,← he] at hh
  apply mul_left_cancel₀ (hn i)
  linear_combination -hh

end Septic.Descent
