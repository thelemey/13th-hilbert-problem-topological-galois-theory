import Septic.QuarticMotionTangentZero
import Septic.QuarticMotionTaylor

/-! Записка 62. §6. Десять многочленов для полной системы с разностями выходов. -/
namespace Septic.QuarticMotion
open Finset MvPolynomial
open scoped Classical
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {J : Ideal A}

abbrev Slot := Label ⊕ Fin 3

def pack (q : Label → A) (p : Fin 3 → A) : Slot → A := Sum.elim q p

def systemValues (q : Label → A) (p : Fin 3 → A) : Slot → A :=
  pack (fun i => if i = 0 then ∏ j, q j else expression p (q i) - expression p (q 0))
    (fun m => ∑ j, q j ^ (m.val+1))

noncomputable def tenEquations (k : Type) [Field k] : Slot → MvPolynomial Slot k :=
  systemValues (fun i => X (.inl i)) (fun j => X (.inr j))

theorem map_system {B : Type} [CommRing B] (f : A →+* B) (q : Label → A) (p : Fin 3 → A) :
    f ∘ systemValues q p = systemValues (f ∘ q) (f ∘ p) := by
  funext i
  cases i with
  | inl l =>
    by_cases h : l = 0
    · simp [systemValues,pack,h,map_prod]
    simp [systemValues,pack,h,expression]
  | inr j => simp [systemValues,pack,map_sum]

theorem evaluate_ten (k : Type) [Field k] [Algebra k A] (x : Slot → A) :
    polySystem (tenEquations k) x = systemValues (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  let f := (aeval x : MvPolynomial Slot k →ₐ[k] A).toRingHom
  have he (u : Slot) : f (X u) = x u := aeval_X _ _
  have hx : f ∘ (fun i : Label => X (Sum.inl i : Slot)) = x ∘ Sum.inl :=
    funext fun i => he (.inl i)
  have hp : f ∘ (fun i : Fin 3 => X (Sum.inr i : Slot)) = x ∘ Sum.inr :=
    funext fun i => he (.inr i)
  have hh := map_system f (fun i => X (.inl i)) (fun j => X (.inr j))
  rw [hx,hp] at hh
  exact hh

end Septic.QuarticMotion
