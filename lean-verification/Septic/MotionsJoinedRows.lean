import Septic.MotionsIndependentRows
import Septic.MotionsMultipleParameters

/-! Записка 61. §6. Два блока коэффициентов в одном поле рациональных параметров. -/
namespace Septic.Motions
open MvPolynomial Finset IntermediateField
open scoped Classical
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] {t : I → M}
variable [Fintype I] [Fintype J] {u : J → E} {g : E} {a : I × J → M} {s : I → J}
open scoped TensorProduct

noncomputable def innerCoeffs (E : Type) [Field E] [Algebra E M] (a : I × J → M)
    (l : I × J) : adjoin E (Set.range a) :=
  ⟨a l,subset_adjoin _ _ (Set.mem_range_self l)⟩

omit [Fintype I] [Fintype J] in
theorem generate_rows (a : I × J → M) :
    adjoin E (Set.range (innerCoeffs E a)) = ⊤ := by
  let B := adjoin E (Set.range a)
  apply IntermediateField.map_injective B.val
  rw [adjoin_map,← Set.range_comp]
  rw [show B.val ∘ innerCoeffs E a = a from rfl]
  change B = _
  ext z
  exact ⟨fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩,by rintro ⟨b,_,rfl⟩;exact b.property⟩

omit [Fintype I] [Fintype J] in
theorem generate_slopes (hm : adjoin E (Set.range a ∪ Set.range t) = ⊤) :
    adjoin (adjoin E (Set.range a)) (Set.range t) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  change x ∈ (adjoin (adjoin E (Set.range a)) (Set.range t)).restrictScalars E
  rw [adjoin_adjoin_left,hm];trivial

omit [Fintype I] in
theorem inner_rows (a : I × J → M) (u : J → E) (i : I) :
    algebraMap (adjoin E (Set.range a)) M (rowFunctions (innerCoeffs E a) u i) =
      rowFunctions a u i := by
  rw [rowFunctions,rowFunctions,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,← IsScalarTower.algebraMap_apply]
  rfl

omit [Fintype I] in
theorem inner_parameters (a : I × J → M) (t : I → M) (u : J → E) (g : E) :
    cutParameters t (rowFunctions (innerCoeffs E a) u)
      (algebraMap E (adjoin E (Set.range a)) g) =
      cutParameters t (rowFunctions a u) (algebraMap E M g) := by
  funext l
  cases l with
  | inl i => rfl
  | inr i =>
    simp only [cutParameters,Sum.elim_inr,intercepts,intercept,inner_rows,
      ← IsScalarTower.algebraMap_apply,Algebra.algebraMap_self,RingHom.id_apply]

end Septic.Motions
