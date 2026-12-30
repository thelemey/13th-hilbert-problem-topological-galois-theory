import Septic.QuarticMotionPlace

/-! Записка 62. §4. Специализация в подполе первых интегралов и перенос равенств. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable {Y Z p' : Label → M} {r : constants D →+* Resid V}

def Specializes (r : constants D →+* Resid V) (x y : M) : Prop :=
  ∃ t : constants D, t.val = y ∧ Reduces V x (r t)

variable {s t : M}

theorem Preserves.fixed (h : Preserves D V r) (ha : D a = 0) : Specializes r a a :=
  ⟨⟨a,ha⟩,rfl,h ⟨a,ha⟩⟩

theorem Specializes.unique (h : Specializes r a b) (h' : Specializes r a c) : b = c := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := h'
  exact congrArg Subtype.val (r.injective (hp.unique hq))

theorem Specializes.sub (h : Specializes r a b) (h' : Specializes r s t) :
    Specializes r (a-s) (b-t) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := h'
  exact ⟨p-q,rfl,by rw [map_sub];exact hp.sub hq⟩

theorem Specializes.mul (h : Specializes r a b) (h' : Specializes r s t) :
    Specializes r (a*s) (b*t) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := h'
  exact ⟨p*q,rfl,by rw [map_mul];exact hp.mul hq⟩

def BasePoint (D : Derivation k M M) (Z p' : Label → M) : Prop :=
  (∀ l, p' l ∈ (⊥ : IntermediateField k M)) ∧ (∃ l, p' l ≠ p' 0) ∧
  ∃ (V : ValuationSubring M) (r : constants D →+* Resid V),
    Preserves D V r ∧ ∀ l, Specializes r (Z l) (p' l)

end Septic.QuarticMotion
