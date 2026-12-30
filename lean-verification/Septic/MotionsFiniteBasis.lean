import Septic.MotionsCountableModel

/-! Записка 61. §6. Выделение конечной части базиса над алгебраическим замыканием дополнения. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F k P I : Type} [Field F] [Field k] [Field P]
    [Algebra F k] [Algebra k P] [Algebra F P] [IsScalarTower F k P]
    {u : ℕ → k} {S : Set P}

theorem select_basis {b : ℕ → k} (hb : IsTranscendenceBasis F b) (e : I ↪ ℕ) :
    let D := adjoin F (b '' (Set.range e)ᶜ)
    IsTranscendenceBasis (algebraicClosure D k) (b ∘ e) := by
  intro D
  let K := algebraicClosure D k
  let v := b ∘ e
  have hv : AlgebraicIndependent D v := by
    apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
    have hh := (AlgebraicIndependent.iff_adjoin_image_compl (Set.range e)).mp hb.1
    let j (i : I) : Set.range e := ⟨e i,Set.mem_range_self i⟩
    have hj : Function.Injective j := fun _ _ he => e.injective (congrArg Subtype.val he)
    exact hh.2.comp j hj
  have hi := hv.extendScalars K
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  let L := adjoin K (Set.range v)
  have he {a : k} (ha : a ∈ D) : a ∈ L :=
    L.algebraMap_mem (algebraMap D K (⟨a,ha⟩ : D))
  letI : Algebra.IsAlgebraic (adjoin F (Set.range b)) k := hb.isAlgebraic_field
  refine ⟨fun a => algebraic_adjoin_of (fun z => algebraic_mem_of (he (D.algebraMap_mem z)))
    ?_ (Algebra.IsAlgebraic.isAlgebraic (R := adjoin F (Set.range b)) a)⟩
  rintro _ ⟨i,rfl⟩
  apply algebraic_mem_of
  by_cases hm : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hm
    exact subset_adjoin K _ (Set.mem_range_self j)
  · exact he (subset_adjoin F _ (Set.mem_image_of_mem b hm))

theorem independent_adjoin_algebraic {F D : Type} [Field F] [Algebra F P] [Field D] [Algebra D P]
    {u : I → P} (hu : AlgebraicIndependent D u) {S : Set P}
    (hc : ∀ a : F, IsAlgebraic D (algebraMap F P a))
    (hs : ∀ a ∈ S, IsAlgebraic D a) : AlgebraicIndependent (adjoin F S) u := by
  let R := algebraicClosure D P
  let B := adjoin F S
  have he (a : B) : algebraMap B P a ∈ R := mem_algebraicClosure_iff.mpr
    (algebraic_adjoin_of hc hs (isAlgebraic_algebraMap a))
  letI : Algebra B R := ((algebraMap B P).codRestrict R he).toAlgebra
  letI : IsScalarTower B R P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (hu.extendScalars R).restrictScalars (algebraMap B R).injective

end Septic.Motions
