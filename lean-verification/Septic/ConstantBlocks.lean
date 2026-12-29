import Septic.NoConstantModel
import Septic.RelativeTupleTrace
import Septic.RelativeForms

/-! Записка 49, §7. Обе семёрки отделены
от поля постоянной кривой над одним и тем же полем пары. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {p q : M} {D : IntermediateField k M} [CharZero k] [IsAlgClosed M]

variable {u : M}

omit [CharZero k] [CharZero M] [IsAlgClosed M] in
theorem constant_join (hi : AlgebraicIndependent k ![p,q])
    (hi' : AlgebraicIndependent D ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hD : D.FG) (hu : u ∈ D) (ht : Transcendental k u) :
    let F := pairBase k p q
    CurveField F (adjoin F (D : Set M)) := by
  intro F
  let L := adjoin F (D : Set M)
  obtain ⟨_,hF,_⟩ := pair_fiber hi hm
  refine ⟨top_fg (join_fg F hD),le_antisymm ((trdeg_le_of_injective L.val L.val.injective).trans hF.le)
    (Cardinal.one_le_iff_ne_zero.mpr ?_)⟩
  intro hz
  letI : Algebra.IsAlgebraic F L := trdeg_eq_zero_iff.mp hz
  have hh : u ∈ L := subset_adjoin F _ hu
  exact moving_in_subfield hi' hu ht ((Algebra.IsAlgebraic.isAlgebraic (⟨u,hh⟩ : L)).algHom L.val)

theorem two_blocks (hi : AlgebraicIndependent k ![p,q])
    (hi' : AlgebraicIndependent D ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG) :
    let F := pairBase k p q
    let L := adjoin F (D : Set M)
    ∀ a b : F, (a:M) = p → (b:M) = q →
      ∀ i, NoPointOver (models (model a) (model b) i) L := by
  intro F L a b ha hb i
  rcases i with _|_
  · exact no_curve_point hi hi' hm hd hD a ha
  have he : F = pairBase k q p := by
    let B (A : IntermediateField k M) := (algebraicClosure A M).restrictScalars k
    exact congrArg B (show k⟮p,q⟯ = k⟮q,p⟯ by rw [Set.pair_comm p q])
  have hh : ![q,p] = ![p,q] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j; fin_cases j <;> simp
  have hk : AlgebraicIndependent k ![q,p] := hh.symm ▸ hi.comp _ (Equiv.swap _ _).injective
  have hj : AlgebraicIndependent D ![q,p] := hh.symm ▸ hi'.comp _ (Equiv.swap _ _).injective
  suffices ∀ z : F, (z:M) = q → NoPointOver (model z) (adjoin F (D : Set M)) from this b hb
  rw [he]
  exact no_curve_point hk hj hm hd hD

end Septic.ConstantCurve
