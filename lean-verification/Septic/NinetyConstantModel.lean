import Septic.NinetyConstantCut

/-! Записка 52. Одновременный выбор алгебраически замкнутого поля и пары параметров, независимой над малой моделью. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical Cardinal
variable {k P : Type} [Field k] [Field P] [Algebra ℚ k] [Algebra ℚ P] [Algebra k P]
    [IsScalarTower ℚ k P]

omit [Algebra ℚ P] in
theorem independent_over_model {F D : Type} [Field F] [Algebra F P] [Field D] [Algebra D P]
    {u : Fin 2 → P} (hu : AlgebraicIndependent D u) {S : Set P}
    (hc : ∀ a : F, IsAlgebraic D (algebraMap F P a))
    (hs : ∀ a ∈ S, IsAlgebraic D a) : AlgebraicIndependent (adjoin F S) u := by
  let R := algebraicClosure D P
  let B := adjoin F S
  have he (a : B) : algebraMap B P a ∈ R := mem_algebraicClosure_iff.mpr
    (algebraic_adjoin_of hc hs (isAlgebraic_algebraMap a))
  letI : Algebra B R := ((algebraMap B P).codRestrict R he).toAlgebra
  letI : IsScalarTower B R P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (hu.extendScalars R).restrictScalars (algebraMap B R).injective

theorem two_constants [IsAlgClosed k] (hk : ℵ₀ ≤ Algebra.trdeg ℚ k)
    {S : Set P} (hs : S.Finite) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra F k)
      (_ : Algebra F P) (_ : IsScalarTower F k P) (u : Fin 2 → k),
      IsTranscendenceBasis F u ∧ AlgebraicIndependent (adjoin F S) (algebraMap k P ∘ u) := by
  obtain ⟨v,hv⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨y,hy⟩ := exists_isTranscendenceBasis k P
  letI : Infinite v := Cardinal.infinite_iff.mpr (by rw [hv.cardinalMk_eq_trdeg]; exact hk)
  obtain ⟨e,D,hi,ha,hv'⟩ := combined_basis hv hy hs
  let B := adjoin ℚ (Subtype.val '' (Set.range e)ᶜ)
  let F := algebraicClosure B k
  refine ⟨F,_,(algebraicClosure.isAlgClosure B k).isAlgClosed,_,_,inferInstance,_,remove_two hv e,
    independent_over_model hi ?_ ha⟩
  intro a
  change IsAlgebraic D (algebraMap k P a.val)
  refine transport_adjoin (algebraMap k P) ?_ (fun _ hz => algebraic_mem_of (hv' _ hz))
    (mem_algebraicClosure_iff.mp a.property)
  intro z
  rw [← IsScalarTower.algebraMap_apply ℚ k P]
  exact algebraic_mem_of (D.algebraMap_mem z)

end Septic.Ninety
