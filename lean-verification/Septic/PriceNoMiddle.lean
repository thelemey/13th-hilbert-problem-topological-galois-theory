import Septic.PriceProductGrowth
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement

/-! Записка 58. §8. Критерий примитивности расширения по совпадениям вложений. -/
namespace Septic.Price
open Module IntermediateField
open scoped Classical IntermediateField
variable {P M Ω : Type} [Field P] [Field M] [Field Ω] [Algebra P M] [Algebra P Ω]

def OffDiagonal (j : M →ₐ[P] Ω) : Prop :=
  ∀ φ ψ : M →ₐ[P] Ω, φ ≠ j → ψ ≠ j → ∀ z, φ z = j z → ψ z = j z

theorem OffDiagonal.no_middle [CharZero P] [IsAlgClosed Ω] [FiniteDimensional P M]
    {j : M →ₐ[P] Ω} (h : OffDiagonal j) : NoMiddle P M := by
  intro S
  have ha : S.IsAlgebraic := fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let R := ha.toIntermediateField
  change R.toSubalgebra = ⊥ ∨ R.toSubalgebra = ⊤
  by_cases hr : R = ⊤
  · right;rw [hr];rfl
  left
  suffices hh : R = ⊥ by rw [hh];rfl
  letI : Algebra R Ω := (j.comp R.val).toRingHom.toAlgebra
  let j' : M →ₐ[R] Ω := ⟨j.toRingHom,fun _ => rfl⟩
  obtain ⟨f,hf⟩ : ∃ f : M →ₐ[R] Ω, f ≠ j' := by
    by_contra! hh
    apply hr
    rw [← finrank_eq_one_iff_eq_top,← AlgHom.card R M Ω]
    exact Fintype.card_eq_one_iff.mpr ⟨j',hh⟩
  let φ : M →ₐ[P] Ω := ⟨f.toRingHom,fun c =>
    (f.commutes (algebraMap P R c)).trans (j.commutes c)⟩
  have hn : φ ≠ j := fun he => hf (AlgHom.ext fun x => DFunLike.congr_fun he x)
  rw [← IntermediateField.finrank_eq_one_iff,← AlgHom.card P R Ω]
  refine Fintype.card_eq_one_iff.mpr ⟨j.comp R.val,?_⟩
  intro g
  obtain ⟨ψ,rfl⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E:=M) g
  by_cases he : ψ = j
  · subst ψ;rfl
  exact AlgHom.ext fun z => h φ ψ hn he z.val (f.commutes z)

end Septic.Price
