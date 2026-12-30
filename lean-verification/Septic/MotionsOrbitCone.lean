import Septic.MotionsFormsClosed
import Septic.MotionsOrbitCoordinates

/-! Записка 61. §6. Конечная параметризация аффинного конуса после фиксации начала отсчёта. -/
namespace Septic.Motions
open Finset
open scoped Classical
variable {M : Type} [Field M] {n : ℕ} {x y : Fin n → M} {i j : Fin n}
    {G : Subgroup (Equiv.Perm (Fin n))}
open MvPolynomial
variable {k : Type} [Field k] [Algebra k M]
variable {S : Finset (MvPolynomial (Fin n) k)}

noncomputable def basedForms (i : Fin n) (S : Finset (MvPolynomial (Fin n) k)) :
    Option S → MvPolynomial (Fin n) k
  | none => X i
  | some p => p.val

def withOrigin {J R : Type} [Zero R] (y : J → R) : Option J → R
  | none => 0
  | some p => y p

theorem OrbitCoordinates.only_origin [Infinite k] (h : OrbitCoordinates G i S)
    (x : Fin n → k) (hx : ∀ p, aeval x (basedForms i S p) = 0) : x = 0 := by
  have hi : x i = 0 := by simpa [basedForms] using hx none
  funext l
  change x l = 0
  rw [← hi]
  by_contra hl
  obtain ⟨p,hp⟩ := h.base_free (show Varies x from ⟨i,l,hl⟩)
  exact hp (hx (some p))

theorem OrbitCoordinates.based_image [IsAlgClosed k] [Infinite k]
    (h : OrbitCoordinates G i S) (y : S → k) :
    (∃ x : Fin n → k, x i = 0 ∧ orbitValues S x = y) ↔
      RingHom.ker (aeval (R:=k) (basedForms i S)) ≤ RingHom.ker (aeval (withOrigin y)) := by
  let d : Option S → ℕ := fun o => o.elim 1 (fun _ => Fintype.card G)
  have hd : ∀ o, 0 < d o := by
    rintro (_|p)
    · exact Nat.one_pos
    · exact Fintype.card_pos
  have hh : ∀ o, (basedForms i S o).IsHomogeneous (d o) := by
    rintro (_|p)
    · exact isHomogeneous_X _ _
    · exact h.homogeneous p.property
  rw [← finite_image h.only_origin hd hh]
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x,?_⟩
    rintro (_|p)
    · simpa [basedForms,withOrigin] using hx
    · rfl
  rintro ⟨x,hx⟩
  exact ⟨x,by simpa [basedForms,withOrigin] using hx none,funext fun p => hx (some p)⟩

end Septic.Motions
