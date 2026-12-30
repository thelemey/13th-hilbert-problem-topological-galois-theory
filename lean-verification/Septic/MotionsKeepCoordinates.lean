import Septic.MotionsMovingIntercept

/-! Записка 61. §6. Две координаты общего сечения вместе с сохраняемым набором алгебраически независимы. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F B] [Algebra B Ω]
    [Algebra F Ω] [IsScalarTower F B Ω] {a : Ω} {f g : B} {ι : Type} {y : ι → B}

theorem keep_coordinates [CharZero B] (ha : Transcendental B a)
    (hy : AlgebraicIndependent F y) (hf : Transcendental (adjoin F (Set.range y)) f) (g : B) :
    let M := B⟮a⟯
    let z := AdjoinSimple.gen B a
    AlgebraicIndependent F (Sum.elim ![intercept z f g,z] (algebraMap B M ∘ y)) := by
  intro M z
  let v := algebraMap B M ∘ y
  let T := adjoin F (Set.range v)
  have ht : Transcendental B z := fun h => ha (h.algHom M.val)
  have hu := hy.sumElim_comp (algebraicIndependent_iff_transcendental.mpr ht)
  obtain ⟨hv,ha'⟩ := AlgebraicIndependent.sumElim_iff.mp hu
  apply AlgebraicIndependent.sumElim_iff.mpr
  refine ⟨hv,algebraicIndependent_adjoin_iff.mp (independent_pair_iff.mpr ⟨?_,?_⟩)⟩
  · exact algebraicIndependent_iff_transcendental.mp (algebraicIndependent_adjoin_iff.mpr ha')
  obtain ⟨d,hz,hd,hne⟩ := tilt_derivation ha hf g
  have hh : ∀ x ∈ T, d x = 0 := by
    apply zero_on_generated
    rintro _ ⟨i,rfl⟩
    exact hd i
  let δ := overConstants d T hh
  have hh' : ∀ x ∈ T⟮z⟯, δ x = 0 := by
    apply zero_on_generated
    rintro _ (rfl : _ = z)
    exact hz
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap B Ω).injective
  intro h
  exact hne (zero_on_algebraic (overConstants δ T⟮z⟯ hh') h)

end Septic.Motions
