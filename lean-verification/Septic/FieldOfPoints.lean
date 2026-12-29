import Septic.OrbitSpan
import Septic.FiniteGeneration
import Septic.FunctionGenus

/-! Записка 49, §7. Поле всех аффинных координат
конечной системы точек. Переход к любому полю их определения. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]

open IntermediateField Deformation Density Cubic Quarter
variable {ι : Type} {W : ι → WeierstrassCurve F}

noncomputable def abscissa {V : WeierstrassCurve M} : V.toAffine.Point → M
  | .zero => 0
  | .some (x := x) _ => x

noncomputable def ordinate {V : WeierstrassCurve M} : V.toAffine.Point → M
  | .zero => 0
  | .some (y := y) _ => y

noncomputable def pointField (X : Family W M) : IntermediateField F M :=
  adjoin F (Set.range (fun i => abscissa (X i)) ∪ Set.range (fun i => ordinate (X i)))

theorem descend {V : WeierstrassCurve F} (K : IntermediateField F M) (P : Points V M)
    (hx : abscissa P ∈ K) (hy : ordinate P ∈ K) :
    ∃ Q : Points V K, Point.map K.val Q = P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | @some x y hp =>
    let a : K := ⟨x,hx⟩
    let b : K := ⟨y,hy⟩
    have hh : (V.baseChange K).toAffine.Nonsingular a b :=
      (V.toAffine.baseChange_nonsingular a b K.val.injective).mp hp
    exact ⟨Point.some hh,rfl⟩

theorem pointField_descent {K : IntermediateField F M} {X : Family W M}
    (hk : pointField X ≤ K) :
    ∃ Y : Family W K, ∀ i, Point.map K.val (Y i) = X i := by
  have hh (i) : ∃ Q : Points (W i) K, Point.map K.val Q = X i :=
    descend K (X i) (hk (subset_adjoin F _ (Or.inl ⟨i,rfl⟩)))
      (hk (subset_adjoin F _ (Or.inr ⟨i,rfl⟩)))
  exact Classical.axiomOfChoice hh

theorem pointField_curve (ht : Algebra.trdeg F M = 1)
    {X : Family W M} {K : IntermediateField F M} (hfg : K.FG)
    (hk : pointField X ≤ K) {i : ι} (hm : Moves F (X i)) : CurveField F K := by
  refine ⟨top_fg hfg,le_antisymm ((trdeg_le_of_injective K.val K.val.injective).trans ht.le)
    (Cardinal.one_le_iff_ne_zero.mpr ?_)⟩
  intro hz
  have hax : Transcendental F (abscissa (X i)) := by
    obtain ⟨x,hx,ht⟩ := hm
    generalize X i = T at hx ⊢
    cases T with
    | zero => contradiction
    | @some y z hh => exact (Option.some.inj hx).symm ▸ ht
  let a : K := ⟨_,hk (subset_adjoin F _ (Or.inl ⟨i,rfl⟩))⟩
  letI : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.mp hz
  exact hax ((Algebra.IsAlgebraic.isAlgebraic a).algHom K.val)

theorem pointField_fg [Fintype ι] (X : Family W M) : (pointField X).FG :=
  fg_adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _))

end Septic.InvariantForm
