import Septic.MotionsCountableBasis

/-! Записка 61. §6. Счётный базис констант, независимый над моделью конечного набора функций. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical Cardinal
variable {k P : Type} [Field k] [Field P] [Algebra ℚ k] [Algebra ℚ P] [Algebra k P]
    [IsScalarTower ℚ k P] {ι ν : Type} {v : ι → k} {y : ν → P}

theorem countable_combined_basis [Infinite ι] (hv : IsTranscendenceBasis ℚ v)
    (hy : IsTranscendenceBasis k y) {S : Set P} (hs : S.Finite) :
    ∃ (e : ℕ ↪ ι) (D : IntermediateField ℚ P),
      AlgebraicIndependent D (algebraMap k P ∘ v ∘ e) ∧
      (∀ a ∈ S, IsAlgebraic D a) ∧
      ∀ a ∈ v '' (Set.range e)ᶜ, algebraMap k P a ∈ D := by
  let w := Sum.elim y (algebraMap k P ∘ v)
  have hw : IsTranscendenceBasis ℚ w := hv.sumElim_comp hy
  letI : Algebra.IsAlgebraic (adjoin ℚ (Set.range w)) P := hw.isAlgebraic_field
  obtain ⟨t,ht,htw,hta⟩ := Ninety.finite_support hs (fun a _ =>
    Algebra.IsAlgebraic.isAlgebraic (R:=adjoin ℚ (Set.range w)) a)
  obtain ⟨e,he⟩ := avoid_countable ((algebraMap k P).injective.comp hv.1.injective) ht
  let j : ℕ ↪ ν ⊕ ι := ⟨Sum.inr ∘ e,Sum.inr_injective.comp e.injective⟩
  let D := adjoin ℚ (w '' (Set.range j)ᶜ)
  have htD : t ⊆ D := by
    intro a ha
    obtain ⟨i,rfl⟩ := htw ha
    apply subset_adjoin ℚ _
    apply Set.mem_image_of_mem
    rintro ⟨n,rfl⟩
    exact he n ha
  refine ⟨e,D,independent_countable hw.1 j,?_,?_⟩
  · intro a ha
    exact algebraic_adjoin_of (fun z => algebraic_mem_of (D.algebraMap_mem z))
      (fun z hz => algebraic_mem_of (htD hz)) (hta a ha)
  · rintro _ ⟨i,hi,rfl⟩
    refine subset_adjoin ℚ _ ⟨Sum.inr i,?_,rfl⟩
    rintro ⟨n,h⟩
    exact hi ⟨n,Sum.inr.inj h⟩


omit [Algebra ℚ P] in
theorem independent_over_small_model {F D : Type} [Field F] [Algebra F P] [Field D] [Algebra D P]
    {u : ℕ → P} (hu : AlgebraicIndependent D u) {S : Set P}
    (hc : ∀ a : F, IsAlgebraic D (algebraMap F P a))
    (hs : ∀ a ∈ S, IsAlgebraic D a) : AlgebraicIndependent (adjoin F S) u := by
  let R := algebraicClosure D P
  let B := adjoin F S
  have he (a : B) : algebraMap B P a ∈ R := mem_algebraicClosure_iff.mpr
    (algebraic_adjoin_of hc hs (isAlgebraic_algebraMap a))
  letI : Algebra B R := ((algebraMap B P).codRestrict R he).toAlgebra
  letI : IsScalarTower B R P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (hu.extendScalars R).restrictScalars (algebraMap B R).injective

theorem countable_constants [IsAlgClosed k] (hk : ℵ₀ ≤ Algebra.trdeg ℚ k)
    {S : Set P} (hs : S.Finite) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra F k)
      (_ : Algebra F P) (_ : IsScalarTower F k P) (u : ℕ → k),
      IsTranscendenceBasis F u ∧ AlgebraicIndependent (adjoin F S) (algebraMap k P ∘ u) := by
  obtain ⟨v,hv⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨y,hy⟩ := exists_isTranscendenceBasis k P
  letI : Infinite v := Cardinal.infinite_iff.mpr (by rw [hv.cardinalMk_eq_trdeg]; exact hk)
  obtain ⟨e,D,hi,ha,hv'⟩ := countable_combined_basis hv hy hs
  let B := adjoin ℚ (Subtype.val '' (Set.range e)ᶜ)
  let F := algebraicClosure B k
  refine ⟨F,_,(algebraicClosure.isAlgClosure B k).isAlgClosed,_,_,inferInstance,_,remove_countable hv e,
    independent_over_small_model hi ?_ ha⟩
  intro a
  change IsAlgebraic D (algebraMap k P a.val)
  refine transport_adjoin (algebraMap k P) ?_ (fun _ hz => algebraic_mem_of (hv' _ hz))
    (mem_algebraicClosure_iff.mp a.property)
  intro z
  rw [← IsScalarTower.algebraMap_apply ℚ k P]
  exact algebraic_mem_of (D.algebraMap_mem z)

end Septic.Motions
