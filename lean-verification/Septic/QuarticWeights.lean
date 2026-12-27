import Septic.BinaryQuartic

/-! Записка 47. Веса гессиана и двух инвариантов. Базовые
преобразования однородных координат работают над любым кольцом. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {P Q : Quartic M}
    {a b c d x y : M}

structure ChangesQ (Q P : Quartic R) (f g : R → R → R) (e : R) : Prop where
  value : ∀ x y, binaryQ P x y = binaryQ Q (f x y) (g x y)
  hess : ∀ x y, binaryQ (hessianQ P) x y = e^2 * binaryQ (hessianQ Q) (f x y) (g x y)
  I : invariantI P = e^4 * invariantI Q
  J : invariantJ P = e^6 * invariantJ Q

theorem ChangesQ.comp {A B C : Quartic R} {f g u v : R → R → R} {s t : R}
    (h : ChangesQ A B f g s) (l : ChangesQ B C u v t) :
    ChangesQ A C (fun x y => f (u x y) (v x y)) (fun x y => g (u x y) (v x y)) (s*t) := by
  constructor
  · intro x y; rw [l.value,h.value]
  · intro x y; rw [l.hess,h.hess]; ring
  · rw [l.I,h.I]; ring
  · rw [l.J,h.J]; ring

theorem changes_flip (Q : Quartic R) :
    ChangesQ Q (flipQ Q) (fun _ y => y) (fun x _ => x) (-1) := by
  constructor
  · intro x y; simp [binaryQ,flipQ]; ring
  · intro x y; simp [binaryQ,flipQ,hessianQ]; ring
  · rw [flip_I]; ring
  · rw [flip_J]; ring

set_option maxHeartbeats 850000 in
theorem changes_shift (Q : Quartic R) (b : R) :
    ChangesQ Q (shiftQ Q b) (fun x y => x+b*y) (fun _ y => y) 1 := by
  constructor
  · intro x y; simp [shiftQ,binaryQ,quarticAt,quarticD]; ring
  · intro x y; simp [shiftQ,binaryQ,hessianQ,quarticAt,quarticD]; ring
  · rw [shift_I]; ring
  · rw [shift_J]; ring

def diagonalQ (Q : Quartic R) (a d : R) : Quartic R :=
  ![Q 0*d^4,Q 1*a*d^3,Q 2*a^2*d^2,Q 3*a^3*d,Q 4*a^4]

theorem changes_diagonal (Q : Quartic R) (a d : R) :
    ChangesQ Q (diagonalQ Q a d) (fun x _ => a*x) (fun _ y => d*y) (a*d) := by
  constructor
  · intro x y; simp [binaryQ,diagonalQ]; ring
  · intro x y; simp [binaryQ,hessianQ,diagonalQ]; ring
  · simp [invariantI,diagonalQ]; ring
  · simp [invariantJ,diagonalQ]; ring

end Septic.Diagram
