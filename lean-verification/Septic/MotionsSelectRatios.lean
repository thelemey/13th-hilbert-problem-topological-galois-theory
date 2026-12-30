import Septic.MotionsHyperplaneDomain
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 61. §6. Выделение независимых координат из заданной системы образующих. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField.algebraAdjoinAdjoin TensorProduct
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {A : I × J → M} {p q : J} {v : J → E}

theorem select_coordinates (h : #I ≤ Algebra.trdeg F (adjoin F (Set.range v))) :
    ∃ w : I ↪ J, AlgebraicIndependent F (v ∘ w) := by
  let R := Algebra.adjoin F (Set.range v)
  let s : Set R := R.val ⁻¹' Set.range v
  have hs : Algebra.adjoin F s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  letI : Algebra.IsAlgebraic (Algebra.adjoin F s) R := by
    rw [hs]
    exact ⟨fun x => isAlgebraic_algebraMap (A:=R) (⟨x,trivial⟩ : (⊤ : Subalgebra F R))⟩
  obtain ⟨b,hb,ht⟩ := exists_isTranscendenceBasis_subset (R:=F) s
  have hn : #I ≤ #b := by
    rw [ht.cardinalMk_eq_trdeg]
    have he := trdeg_add_eq F (Algebra.adjoin F (Set.range v)) (A:=adjoin F (Set.range v))
    rw [trdeg_eq_zero (R:=Algebra.adjoin F (Set.range v)),add_zero] at he
    rwa [← he] at h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hn
  have hi := (ht.1.comp e e.injective).map' (f:=R.val) Subtype.val_injective
  have he : ∀ i, ∃ j, v j = R.val (e i) := fun i => hb (e i).property
  choose t ht' using he
  have heq : v ∘ t = R.val ∘ (Subtype.val ∘ e) := funext ht'
  rw [← heq] at hi
  exact ⟨⟨t,Function.Injective.of_comp hi.injective⟩,hi⟩

theorem select_ratios (hp : v p ≠ 0)
    (h : #(Option I) ≤ Algebra.trdeg F (adjoin F (Set.range (fun j => v j / v p)))) :
    ∃ q, q ≠ p ∧ ∃ s : I → other p q,
      AlgebraicIndependent F (joinCoordinates (remaining v p q ∘ s) (v q/v p)) := by
  obtain ⟨w,hw⟩ := select_coordinates h
  have hn (l : Option I) : w l ≠ p := by
    intro he
    have hu := hw.transcendental l
    simp only [Function.comp_apply,he,div_self hp] at hu
    exact hu isAlgebraic_one
  let s : I → other p (w none) := fun i =>
    ⟨w (some i),hn _,fun he => Option.some_ne_none i (w.injective he)⟩
  refine ⟨w none,hn _,s,?_⟩
  have he : joinCoordinates (remaining v p (w none) ∘ s) (v (w none)/v p) =
      (fun j => v j / v p) ∘ w := by funext l;cases l <;> rfl
  rwa [he]

end Septic.Motions
