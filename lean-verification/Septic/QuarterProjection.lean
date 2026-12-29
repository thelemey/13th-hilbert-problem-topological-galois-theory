import Septic.QuarterFrame
import Septic.QuarterParameter

/-! Записка 49, §1. Проекция кривой Вейерштрасса на прямую.
Точка на бесконечности отвечает none. Каждый непустой слой состоит
из P и -P с возможным совпадением, в том числе над точкой ветвления. -/
namespace Septic.Quarter
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {E M : Type} [Field E] [Field M] {W : WeierstrassCurve M}

def axis : W.toAffine.Point → Option M
  | .zero => none
  | .some (x := x) _ => some x

theorem axis_neg (P : W.toAffine.Point) : axis (-P) = axis P := by
  cases P <;> rfl

theorem axis_fiber (P Q : W.toAffine.Point) :
    axis P = axis Q ↔ P = Q ∨ P = -Q := by
  refine ⟨?_,fun h => h.elim (congrArg axis)
    (fun e => (congrArg axis e).trans (axis_neg Q))⟩
  rintro h
  cases P with
  | zero =>
    cases Q with
    | zero => exact Or.inl rfl
    | some => contradiction
  | @some x y hp =>
    cases Q with
    | zero => contradiction
    | @some x' z hq =>
      have he : x = x' := Option.some.inj h
      subst x'
      have h₁ := (equation_iff ..).mp hp.1
      have h₂ := (equation_iff ..).mp hq.1
      have h₃ : (y-z)*(y-W.toAffine.negY x z) = 0 := by
        unfold negY
        linear_combination h₁-h₂
      rw [Point.neg_some,Point.some.injEq,Point.some.injEq]
      simpa only [true_and] using (mul_eq_zero.mp h₃).imp sub_eq_zero.mp sub_eq_zero.mp

variable [Algebra E M]

def RationalPoint (E : Type) [Field E] [Algebra E M] (P : W.toAffine.Point) : Prop :=
  ∃ (r s : E) (h : W.toAffine.Nonsingular (algebraMap E M r) (algebraMap E M s)),
    P = Point.some h

theorem curve_over (b : E) : (curve b).baseChange M = curve (algebraMap E M b) := by
  simp [curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]

theorem point_over (b : E) [(curve (algebraMap E M b)).IsElliptic] :
    RationalPoint E (point (algebraMap E M b)) := by
  have h : (curve (algebraMap E M b)).toAffine.Nonsingular (algebraMap E M b)
      (algebraMap E M (-(b^2))) := by
    rw [map_neg,map_pow]
    exact marked _
  refine ⟨b,-(b^2),h,?_⟩
  rw [point,Point.some.injEq,map_neg,map_pow]
  exact ⟨rfl,rfl⟩

/-- Coordinates are in the common splitting field. The condition on X and Z
records the Galois action on the points, not just on their first projections.
The same frame f is used both times. -/
def Projects (ρ : A7 ≃* (M ≃ₐ[E] M)) (x t : Label → M)
    (W : WeierstrassCurve M) (H : W.toAffine.Point) : Prop :=
  ∃ (f : Frame E) (X Z V : Label → M)
    (h : ∀ i, W.toAffine.Nonsingular (X i) (Z i)),
    PermutesSeven ρ X ∧ PermutesSeven ρ Z ∧ PermutesSeven ρ V ∧
    f.On X x ∧ f.On V t ∧ ∀ i, axis (Point.some (h i) + H) = some (V i)

def EllipticShift (k : Type) [Field k] [Algebra k M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (x t : Label → M) : Prop :=
  ∃ (V : WeierstrassCurve E) (W : WeierstrassCurve M) (_ : W.IsElliptic)
    (H : W.toAffine.Point), V.baseChange M = W ∧ Transcendental k W.j ∧
    RationalPoint E H ∧ addOrderOf H = 4 ∧ Projects ρ x t W H

theorem EllipticShift.permutes {k : Type} [Field k] [Algebra k M]
    {ρ : A7 ≃* (M ≃ₐ[E] M)} {x t : Label → M} (h : EllipticShift k ρ x t) :
    PermutesSeven ρ t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_,ht,_⟩ := h
  exact ht.permutes hv

end
end Septic.Quarter
