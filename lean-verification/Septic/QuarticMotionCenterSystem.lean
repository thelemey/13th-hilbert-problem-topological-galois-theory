import Septic.QuarticMotionTenEquations

/-! Записка 62. §6. Выделение уравнений входа и шести центрированных значений. -/
namespace Septic.QuarticMotion
open Finset MvPolynomial
open scoped Classical
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {J : Ideal A}
variable {q : Label → k} {p : Fin 3 → k} {u : k}
variable {x : Slot → A} {y : Label → A}

def inputEquations (x : Slot → A) :=
  (∏ i : Label, x (.inl i)) = -1 ∧ ∀ j : Fin 3, (∑ i : Label, x (.inl i) ^ (j.val+1)) = 0

def centeredOutput (x : Slot → A) (i : Label) :=
  expression (x ∘ Sum.inr) (x (.inl i)) - expression (x ∘ Sum.inr) (x (.inl 0))

def targetValues (y : Label → A) : Slot → A :=
  pack (fun i => if i = 0 then -1 else y i) 0

theorem system_iff (hy : y 0 = 0) :
    systemValues (x ∘ Sum.inl) (x ∘ Sum.inr) = targetValues y ↔
      inputEquations x ∧ centeredOutput x = y := by
  constructor
  · intro h
    refine ⟨⟨?_,fun j => congrFun h (.inr j)⟩,?_⟩
    · simpa [systemValues,targetValues,pack] using congrFun h (.inl 0)
    funext i
    by_cases hi : i = 0
    · simp [centeredOutput,hi,hy]
    simpa [centeredOutput,systemValues,targetValues,pack,hi] using congrFun h (.inl i)
  rintro ⟨⟨hp,hs⟩,he⟩
  funext i
  cases i with
  | inl l =>
    by_cases hl : l = 0
    · simp [systemValues,targetValues,pack,hl,hp]
    simpa [centeredOutput,systemValues,targetValues,pack,hl] using congrFun he l
  | inr j => exact hs j

theorem centered_at (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u) :
    centeredOutput (pack q p) = 0 := by
  have hh (i : Label) : expression p (q i) = -u := by
    change (q i)^4 + p 0*(q i)^3 + p 1*(q i)^2 + p 2*(q i) = _
    rw [← quartic_eval,he,Polynomial.eval_sub,Polynomial.eval_C,factor_zero,zero_sub]
  funext i
  change expression p (q i) - expression p (q 0) = 0
  rw [hh,hh,sub_self]

end Septic.QuarticMotion
