import Septic.MotionsShiftParameters
import Septic.MotionsSecantSlopes

/-! Записка 61. §6. Общие линейные комбинации сохраняют требуемое число независимых координат. -/
namespace Septic.Motions
open MvPolynomial Finset IntermediateField
open scoped Classical
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] {t : I → M}
variable [Fintype I] [Fintype J] {u : J → E} {g : E} {a : I × J → M} {s : I → J}

def rowFunctions (a : I × J → M) (u : J → E) (i : I) := ∑ j, a (i,j)*algebraMap E M (u j)

noncomputable def rowForms (I : Type) (u : J → E) (g : E) :
    Option I → MvPolynomial (I × J) E :=
  joinCoordinates (fun i => ∑ j, X (i,j)*C (u j)) (C g)

omit [Fintype I] [Algebra F E] [Algebra F M] [IsScalarTower F E M] in
theorem row_eval (a : I × J → M) (u : J → E) (g : E) :
    (fun q => aeval a (rowForms I u g q)) = joinCoordinates (rowFunctions a u) (algebraMap E M g) := by
  funext q
  cases q <;> simp [rowForms,joinCoordinates,rowFunctions]

omit [Fintype I] in
theorem row_special (s : I → J) (u : J → E) (g : E) :
    (fun q => aeval (algebraMap F E ∘ (fun p : I × J => if p.2 = s p.1 then (1:F) else 0))
      (rowForms I u g q)) = joinCoordinates (u ∘ s) g := by
  rw [row_eval]
  funext q
  cases q <;> simp [joinCoordinates,rowFunctions,apply_ite]

theorem independent_rows (hs : AlgebraicIndependent F (joinCoordinates (u ∘ s) g))
    (ha : AlgebraicIndependent E a) :
    AlgebraicIndependent (adjoin F (Set.range a))
      (joinCoordinates (rowFunctions a u) (algebraMap E M g)) := by
  let c := fun p : I × J => if p.2 = s p.1 then (1:F) else 0
  have hh : AlgebraicIndependent F
      (fun q => aeval (algebraMap F E ∘ c) (rowForms I u g q)) := by
    unfold c
    rw [row_special]; exact hs
  rw [← row_eval]
  exact independent_at _ c hh ha

end Septic.Motions
