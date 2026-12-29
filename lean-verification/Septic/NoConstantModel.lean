import Septic.ShiftPoints
import Septic.ManyCurves

/-! Записка 49, §7. Постоянная кривая не отображается
непостоянно на короткую модель с переменным модулем.
Доказательство без предположений о якобианах. -/
namespace Septic.ConstantCurve
open IntermediateField Deformation
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {p q : M} {D : IntermediateField k M} [CharZero k] [IsAlgClosed M]

open Twist Density InvariantForm Cubic
variable {x y : M}

omit [CharZero k] [CharZero M] [IsAlgClosed M] in
theorem join_fg (F : IntermediateField k M) (hD : D.FG) :
    (adjoin F (D : Set M)).FG := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hD
  have he : adjoin F (adjoin k s : Set M) = adjoin F s := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      exact (show adjoin k s ≤ (adjoin F s).restrictScalars k from
        adjoin_le_iff.mpr (subset_adjoin F s))
    exact adjoin_le_iff.mpr (fun x hx => subset_adjoin F _ (subset_adjoin k s hx))
  rw [he]
  exact fg_adjoin_of_finite hs

theorem no_constant_model (hi : AlgebraicIndependent k ![p,q])
    (hi' : AlgebraicIndependent D ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG)
    (hr : x ∈ adjoin (pairBase k p q) (D : Set M))
    (hs : y ∈ adjoin (pairBase k p q) (D : Set M)) (he : OnModel p x y) :
    ¬ Transcendental (pairBase k p q) x := by
  intro hx
  let F := pairBase k p q
  let L := adjoin F (D : Set M)
  obtain ⟨_,ht,_⟩ := pair_fiber hi hm
  have hL : CurveField F L := by
    refine ⟨top_fg (join_fg F hD),le_antisymm ((trdeg_le_of_injective L.val L.val.injective).trans ht.le)
      (Cardinal.one_le_iff_ne_zero.mpr ?_)⟩
    intro hz
    letI : Algebra.IsAlgebraic F L := trdeg_eq_zero_iff.mp hz
    exact hx ((Algebra.IsAlgebraic.isAlgebraic (⟨x,hr⟩ : L)).algHom L.val)
  let n := gapGenus F L + 1
  choose a P ha hu hr' hs' using fun i : Fin n => shift_points hi hi' hm hd hx hr hs he i
  have hh : pointField P ≤ L := by
    apply adjoin_le_iff.mpr
    rintro z (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hr' i
    · exact hs' i
  exact (Nat.not_succ_le_self _) (many_curves hi hm a ha P hu hL hh)

theorem no_curve_point (hi : AlgebraicIndependent k ![p,q])
    (hi' : AlgebraicIndependent D ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG)
    (a : pairBase k p q) (ha : (a:M) = p) (P : Points (model a) M)
    (hr : abscissa P ∈ adjoin (pairBase k p q) (D : Set M))
    (hs : ordinate P ∈ adjoin (pairBase k p q) (D : Set M)) :
    ¬ Moves (pairBase k p q) P := by
  rintro ⟨z,hz,ht⟩
  cases P with
  | zero => contradiction
  | @some x y hp =>
    have he : OnModel (a:M) x y := equation_model hp
    rw [ha] at he
    obtain rfl : x = z := Option.some.inj hz
    exact no_constant_model hi hi' hm hd hD hr hs he ht

end Septic.ConstantCurve
