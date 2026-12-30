import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Rename

/-! Записка 04. §7, лемма 4. Выделение независимых координат в аффинном координатном кольце. -/
namespace Septic.CurveIndex
open MvPolynomial Cardinal
open scoped Classical
variable {k I : Type} [Field k] {r : ℕ} {P : Ideal (MvPolynomial I k)}

noncomputable def classTuple (P : Ideal (MvPolynomial I k)) (i : I) :=
  Ideal.Quotient.mk P (X i)

theorem class_evaluate (P : Ideal (MvPolynomial I k)) :
    aeval (classTuple P) = Ideal.Quotient.mkₐ k P := by
  ext i
  rw [aeval_X]
  rfl

theorem class_generate (P : Ideal (MvPolynomial I k)) :
    Algebra.adjoin k (Set.range (classTuple P)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval,class_evaluate]
  exact top_le_iff.mp fun a _ => Ideal.Quotient.mkₐ_surjective k P a

theorem class_independent [P.IsPrime]
    (hd : #(Fin r) ≤ Algebra.trdeg k (MvPolynomial I k ⧸ P)) :
    ∃ t : Fin r → I, AlgebraicIndependent k (classTuple P ∘ t) := by
  let A := MvPolynomial I k ⧸ P
  letI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (classTuple P))) A := by
    rw [class_generate]
    exact ⟨fun a => isAlgebraic_algebraMap (A:=A) (⟨a,trivial⟩ : (⊤ : Subalgebra k A))⟩
  obtain ⟨b,hb,ht⟩ := exists_isTranscendenceBasis_subset (R:=k) (Set.range (classTuple P))
  have hl : #(Fin r) ≤ #b := by rwa [ht.cardinalMk_eq_trdeg]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hl
  have he (i) : ∃ j, classTuple P j = (e i).val := hb (e i).property
  choose t h using he
  refine ⟨t,?_⟩
  rw [show classTuple P ∘ t = Subtype.val ∘ e from funext h]
  exact ht.1.comp e e.injective

end Septic.CurveIndex
