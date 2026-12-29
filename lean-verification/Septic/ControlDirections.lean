import Septic.NormalRows

/-! Записка 49, предложение 3. Направление задаётся тремя
коэффициентами. Два независимых теста на направлениях обеспечивают
две независимые строки в проверяемой системе. -/
namespace Septic.Control
open Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q r : Row M}
    {y : Label → Row M}

noncomputable def direction (d : Fin 3 → Derivation k M M) (w : Row M) :=
  w 0 • d 0 + w 1 • d 1 + w 2 • d 2

theorem direction_apply (d : Fin 3 → Derivation k M M) (w : Row M) (a : M) :
    direction d w a = pairing w (gradientRow d a) := by
  simp [direction,pairing,gradientRow]

theorem lagrange (u v p q : Row M) :
    pairing (normal u v) (normal p q) =
      pairing u p * pairing v q - pairing u q * pairing v p := by
  simp [normal,pairing]
  ring

theorem two_rows (hn : pairing r (normal p q) ≠ 0)
    (h : ∀ w : Row M, (∀ i, pairing w (y i) = 0) →
      pairing w p = 0 ∧ pairing w q = 0) :
    ∃ i j, normal (y i) (y j) ≠ 0 := by
  let u := normal r p
  let v := normal r q
  have ha : pairing u p = 0 := by simp [pairing,u,normal]; ring
  have hb : pairing u q ≠ 0 := by
    convert hn using 1
    simp [pairing,u,normal]; ring
  have hc : pairing v p ≠ 0 := by
    convert neg_ne_zero.mpr hn using 1
    simp [pairing,v,normal]; ring
  by_contra! hh
  apply hb
  apply (h u ?_).2
  intro i
  let w := pairing u (y i) • v - pairing v (y i) • u
  have he (z : Row M) :
      pairing w z = pairing u (y i)*pairing v z - pairing v (y i)*pairing u z := by
    simp [pairing,w]; ring
  have hz (j) : pairing w (y j) = 0 := by
    rw [he,mul_comm (pairing v (y i)),← lagrange,hh]
    simp [pairing]
  have hp := (h w hz).1
  rw [he,ha,mul_zero,sub_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_right hc

theorem rank_or_kernel (w : Row M) (i j : Label)
    (hw : w = normal (y i) (y j))
    (h : ¬ ∃ s : Fin 3 → Label, determinant (y ∘ s) ≠ 0) :
    ∀ l, pairing w (y l) = 0 := by
  intro l
  have he : pairing w (y l) = determinant (y ∘ ![l,i,j]) := by
    simp [hw,pairing,determinant,mul_comm]
  exact he.trans (not_not.mp (fun hn => h ⟨_,hn⟩))

end Septic.Control
