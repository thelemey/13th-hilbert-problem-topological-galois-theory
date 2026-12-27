import Septic.ArrowBranch

/-! Записка 47. Непересечение множеств значений ветвления
на проективной прямой цели, включая точку [1:0]. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {A : Form M} {x t : Label → M} {p q : M}
open Polynomial

def rightCoeffs (p : M) : Row M := ![p^2,-2*p,1]

def targetFiber (P Q : Row M) (a b : M) : Row M := fun i => b*P i - a*Q i

def IsBranchValue (P Q : Row M) (a b : M) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ binaryDisc (targetFiber P Q a b) = 0

def SeparateBranches (A : Form M) (p q : M) : Prop :=
  ∀ a b, IsBranchValue (rightCoeffs p) (rightCoeffs q) a b →
    ¬ IsBranchValue (leftCoeffs A p) (leftCoeffs A q) a b

theorem eval_right (p t : M) : quad (rightCoeffs p) t = aeval t (criticalFactor p) := by
  simp [quad,rightCoeffs,criticalFactor]
  ring

theorem eval_left (A : Form M) (p x : M) : quad (leftCoeffs A p) x = aeval x (arrowFactor A p) := by
  rw [arrow_eval]
  simp [leftCoeffs,specialize,quad,transpose]
  ring

theorem target_eval (P Q : Row M) (a b x : M) :
    quad (targetFiber P Q a b) x = b*quad P x - a*quad Q x := by
  simp [quad,targetFiber]
  ring

theorem right_branch [CharZero M] (hn : p-q ≠ 0) (a b : M) :
    IsBranchValue (rightCoeffs p) (rightCoeffs q) a b ↔
      (a ≠ 0 ∨ b ≠ 0) ∧ (a = 0 ∨ b = 0) := by
  have he : binaryDisc (targetFiber (rightCoeffs p) (rightCoeffs q) a b) =
      4*a*b*(p-q)^2 := by
    simp [binaryDisc,targetFiber,rightCoeffs]
    ring
  simp [IsBranchValue,he,mul_eq_zero,hn]

theorem DiagramAt.separate [CharZero M] (h : DiagramAt x t A)
    (hs : SmoothDiagram A) (hc : CriticalPairData (chart A) p q)
    (hn : p ≠ q) : SeparateBranches A p q := by
  have hp := (h.columns hc).unramified hs (sub_ne_zero.mpr hn) hc.left hc.right
  have hq := (h.columns hc).swap.unramified hs (sub_ne_zero.mpr hn.symm) hc.right hc.left
  intro a b hb hl
  obtain ⟨hne,hz⟩ := (right_branch (sub_ne_zero.mpr hn) a b).mp hb
  have hd := hl.2
  rcases hz with rfl|rfl
  · apply mul_ne_zero (pow_ne_zero 2 (hne.resolve_left (by simp))) hp
    unfold binaryDisc targetFiber at hd
    unfold binaryDisc
    linear_combination hd
  · apply mul_ne_zero (pow_ne_zero 2 (hne.resolve_right (by simp))) hq
    unfold binaryDisc targetFiber at hd
    unfold binaryDisc
    linear_combination hd

end Septic.Diagram
