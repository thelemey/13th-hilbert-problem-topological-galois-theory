import Septic.QuarticMotionRationalResidue

/-! Записка 62. §8. Рациональное подполе, сохраняемое специализацией. -/
namespace Septic.QuarticMotion
open IntermediateField MvPolynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    [Algebra k (Resid V)] {I : Type} {x : I → M} {y : I → Resid V}

theorem rational_map (hb : OverBase V (algebraMap k (Resid V)))
    (hr : ∀ i, Reduces V (x i) (y i)) (hi : AlgebraicIndependent k y) :
    ∃ σ : adjoin k (Set.range x) →ₐ[k] Resid V, (∀ a : adjoin k (Set.range x), Reduces V (a : M) (σ a)) ∧
      Set.range σ = (adjoin k (Set.range y) : Set (Resid V)) := by
  let F := adjoin k (Set.range x)
  choose g hg he using fun a : F => rational_finite hb hr hi a.property
  let σ : F →ₐ[k] Resid V := {
    toFun := g
    map_zero' := (he 0).unique (Reduces.zero V)
    map_one' := (he 1).unique (Reduces.one V)
    map_add' := fun a b => (he (a+b)).unique ((he a).add (he b))
    map_mul' := fun a b => (he (a*b)).unique ((he a).mul (he b))
    commutes' := fun a => (he _).unique (hb a) }
  refine ⟨σ,he,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact hg a
  change adjoin k (Set.range y) ≤ σ.fieldRange
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  let a : F := ⟨_,subset_adjoin k _ (Set.mem_range_self i)⟩
  exact ⟨a,(he a).unique (hr i)⟩

end Septic.QuarticMotion
