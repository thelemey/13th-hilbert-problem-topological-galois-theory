import Septic.PriceSecantEmbedding
import Septic.MotionsShiftParameters

/-! Записка 58. §8. Алгебраическая независимость параметров гиперплоскости через специализацию. -/
namespace Septic.Price
open Finset MvPolynomial IntermediateField Module
open scoped Classical WithZero IntermediateField
variable {k U M : Type} [Field k] [Field U] [Field M] [Algebra k U]
    [Algebra k M] [Algebra U M] [IsScalarTower k U M] {n : ℕ}
    {f : Fin n → U} {t : Fin n → M} {q : Fin n}

noncomputable def cutCoords (t : Fin n → M) (f : Fin n → U) : Fin (n+1) → M :=
  Fin.cons (incidenceValue t f) t

theorem cut_independent (ht : AlgebraicIndependent U t) (ha : Transcendental k (f q)) :
    AlgebraicIndependent k (cutCoords t f) := by
  let Y : Unit → MvPolynomial (Fin n) U := fun _ => ∑ i, X i * C (f i)
  let c (i : Fin n) : k := if i = q then 1 else 0
  have he : AlgebraicIndependent k (fun j => aeval (algebraMap k U ∘ c) (Y j)) := by
    rw [algebraicIndependent_unique_type_iff]
    simpa [Y,c,apply_ite] using ha
  have hh := Motions.independent_at Y c he ht
  have hy : Transcendental (adjoin k (Set.range t)) (incidenceValue t f) := by
    simpa [Y,incidenceValue] using hh.transcendental ()
  have hs : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim (incidenceValue t f) t) :=
    AlgebraicIndependent.option_iff.mpr ⟨ht.restrictScalars (algebraMap k U).injective,
      IntermediateField.transcendental_adjoin_iff.mp hy⟩
  convert hs.comp (finSuccEquiv n) (finSuccEquiv n).injective using 1
  funext i
  cases i using Fin.cases <;> simp [cutCoords]

end Septic.Price
