import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 39, §4. Алгебраическая часть критерия.
Все поля имеют носитель в Type 0. На реализацию чётных перестановок
наложено явное условие. Общих положений о геометрии оно не требует. -/

namespace Septic
open Cardinal MulAction
open scoped IntermediateField.algebraAdjoinAdjoin

abbrev Label := Fin 7
abbrev Triple := Fin 3 ↪ Label
abbrev A7 := alternatingGroup Label

theorem moveTriple (u v : Triple) : ∃ g : A7, g • u = v := by
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsMultiplyPretransitive A7 Label 3 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  exact MulAction.exists_smul_eq A7 u v

variable {k M : Type} [Field k] [Field M] [Algebra k M]

/-- Every even permutation is induced by a k-automorphism. -/
def Realizes (k : Type) [Field k] [Algebra k M] (y : Label → M) : Prop :=
  ∀ g : A7, ∃ σ : M ≃ₐ[k] M, ∀ i, σ (y i) = y (g • i)

theorem triple_independence {y : Label → M} (h : Realizes k y) (u v : Triple) :
    AlgebraicIndependent k (y ∘ u) ↔ AlgebraicIndependent k (y ∘ v) := by
  obtain ⟨g, rfl⟩ := moveTriple u v
  obtain ⟨σ, hσ⟩ := h g
  have he : σ.toAlgHom ∘ (y ∘ u) = y ∘ (g • u) := funext fun i => hσ (u i)
  rw [← he, σ.toAlgHom.algebraicIndependent_iff σ.injective]

/-- Extract an independent triple from generators, including the case of
repeated values in the indexing family. -/
theorem exists_triple {y : Label → M}
    (h : 3 ≤ Algebra.trdeg k (Algebra.adjoin k (Set.range y))) :
    ∃ t : Triple, AlgebraicIndependent k (y ∘ t) := by
  let R := Algebra.adjoin k (Set.range y)
  let s : Set R := R.val ⁻¹' Set.range y
  have hs : Algebra.adjoin k s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  letI : Algebra.IsAlgebraic (Algebra.adjoin k s) R := by
    rw [hs]
    exact ⟨fun x => isAlgebraic_algebraMap (A := R) (⟨x, trivial⟩ : (⊤ : Subalgebra k R))⟩
  obtain ⟨b, hb, basis⟩ := exists_isTranscendenceBasis_subset (R := k) s
  have hn : #(Fin 3) ≤ #b := by
    rw [Cardinal.mk_fin, basis.cardinalMk_eq_trdeg]
    simpa using h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hn
  have hi := (basis.1.comp e e.injective).map' (f := R.val) Subtype.val_injective
  have he : ∀ i, ∃ j, y j = R.val (e i) := fun i => hb (e i).property
  choose t ht using he
  have heq : y ∘ t = R.val ∘ (Subtype.val ∘ e) := funext ht
  rw [← heq] at hi
  exact ⟨⟨t, Function.Injective.of_comp hi.injective⟩, hi⟩

/-- Note 39. The three generators may be chosen in advance. -/
theorem triple_criterion {y : Label → M} (h : Realizes k y) (u : Triple) :
    ¬ AlgebraicIndependent k (y ∘ u) ↔
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range y)) < 3 := by
  have hdeg := trdeg_add_eq k (Algebra.adjoin k (Set.range y))
    (A := IntermediateField.adjoin k (Set.range y))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range y)), add_zero] at hdeg
  rw [← hdeg, lt_iff_not_ge]
  apply not_congr
  constructor
  · intro hu
    let R := Algebra.adjoin k (Set.range y)
    let w : Fin 3 → R := fun i => ⟨y (u i), Algebra.subset_adjoin (Set.mem_range_self _)⟩
    have hw : AlgebraicIndependent k w := AlgebraicIndependent.of_comp R.val hu
    simpa using hw.cardinalMk_le_trdeg
  · intro ht
    obtain ⟨v,hv⟩ := exists_triple ht
    exact (triple_independence h u v).mpr hv

/-- A change of variable defined over the *current* coefficient field E
is equivariant, even if its coefficients are not constants over k. -/
theorem tschirnhaus {E : Type} [Field E] [Algebra E M] [Algebra k E]
    [IsScalarTower k E M] {x : Label → M} (h : Realizes E x) (P : Polynomial E)
    (u : Triple) :
    let y := fun i => Polynomial.aeval (x i) P
    ¬ AlgebraicIndependent k (y ∘ u) ↔
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range y)) < 3 := by
  intro y
  apply triple_criterion
  intro g
  obtain ⟨σ, hg⟩ := h g
  refine ⟨σ.restrictScalars k, fun i => ?_⟩
  change σ (Polynomial.aeval (x i) P) = Polynomial.aeval (x (g • i)) P
  rw [← hg, Polynomial.aeval_algHom_apply]

end Septic
