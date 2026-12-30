import Septic.TorusTransport
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 57. §2. Помещение конечной башни в одно конечное расширение Галуа. -/
namespace Septic.Torus
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {A B D E F K L : IntermediateField k Ω} {n m d : ℕ} {u v : List ℕ}

theorem restrict_galois (N : IntermediateField K Ω) [FiniteDimensional K N] [IsGalois K N]
    (h : K ≤ N.restrictScalars k) :
    FiniteDimensional (restrict h) (N.restrictScalars k) ∧ IsGalois (restrict h) (N.restrictScalars k) := by
  let M := N.restrictScalars k
  let f := (restrict_algEquiv h).toRingEquiv
  let g : N ≃+* M := RingEquiv.refl N
  have he : (algebraMap (restrict h) M).comp f = (g : N →+* M).comp (algebraMap K N) := by
    ext
    rfl
  have hd := Algebra.finrank_eq_of_equiv_equiv f g he
  exact ⟨FiniteDimensional.of_finrank_pos (by rw [← hd];exact Module.finrank_pos),
    IsGalois.of_equiv_equiv (f:=f) (g:=g) he⟩

theorem finite_hull [IsAlgClosed Ω] [CharZero Ω] (h : K ≤ E) (hd : 0 < extensionDegree K E) :
    ∃ (M : IntermediateField k Ω) (hl : E ≤ M),
      FiniteDimensional (restrict (h.trans hl)) M ∧ IsGalois (restrict (h.trans hl)) M := by
  let A := extendScalars h
  let N := normalClosure K A Ω
  rw [degree_eq h] at hd
  letI : FiniteDimensional K A := FiniteDimensional.of_finrank_pos hd
  letI : IsNormalClosure K A N := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    (fun _ => IsAlgClosed.splits_codomain _)
  letI : Normal K N := IsNormalClosure.normal (K:=A)
  letI : IsGalois K N := ⟨⟩
  have hl : E ≤ N.restrictScalars k := fun _ hz => le_normalClosure A hz
  exact ⟨_,hl,restrict_galois N (h.trans hl)⟩

theorem Route.hull [IsAlgClosed Ω] [CharZero Ω] (h : Route K E u) :
    ∃ (M : IntermediateField k Ω) (hl : E ≤ M),
      FiniteDimensional (restrict (h.le.trans hl)) M ∧ IsGalois (restrict (h.le.trans hl)) M := by
  exact finite_hull h.le h.degree

end Septic.Torus
