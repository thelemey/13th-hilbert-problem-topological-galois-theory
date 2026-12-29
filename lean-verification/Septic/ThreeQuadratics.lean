import Septic.TwoConjugates
import Septic.FieldDegrees

/-! Записка 50. Три квадратичных шага дают делимость степени на всём участке. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

def ThreeQuadratics (K E : IntermediateField k M) : Prop :=
  ∃ x y z : M, QuadraticOver K x ∧ QuadraticOver (enlarge K x) y ∧
    QuadraticOver (enlarge (enlarge K x) y) z ∧ enlarge (enlarge (enlarge K x) y) z = E

theorem QuadraticOver.divides {x : M} (h : QuadraticOver D x) :
    extensionDegree D (enlarge D x) ∣ 2 := by
  rw [enlarge,degree_restrict]
  exact h.bound.2

theorem QuadraticOver.allowed [CharZero M] {x : M} (h : QuadraticOver D x) :
    Step D (enlarge D x) := by
  obtain ⟨a,b,he⟩ := h
  exact quadratic_step a b he

theorem ThreeQuadratics.divides (h : ThreeQuadratics K E) :
    extensionDegree K E ∣ 8 := by
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := h
  have he := Nat.mul_dvd_mul (Nat.mul_dvd_mul hx.divides hy.divides) hz.divides
  rw [degree_mul (le_enlarge _ _) (le_enlarge _ _),
    degree_mul ((le_enlarge _ _).trans (le_enlarge _ _)) (le_enlarge _ _)] at he
  exact he

theorem ThreeQuadratics.steps [CharZero M] (h : ThreeQuadratics K E) :
    ∃ U V : IntermediateField k M, Step K U ∧ Step U V ∧ Step V E := by
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := h
  exact ⟨_,_,hx.allowed,hy.allowed,hz.allowed⟩

end Septic.Descent
