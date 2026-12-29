import Septic.AxisMovement
import Septic.FiniteFrame
import Septic.ConjugateConfiguration
import Septic.FreeHessian

/-! Записка 49, §6. Если семь сдвигов постоянны, то две проекции
двух общих точек с этими сдвигами сопряжены над константами. -/
namespace Septic.Cubic
open scoped Classical
open WeierstrassCurve Affine Quarter IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W : WeierstrassCurve F} {x t : Label → M}

theorem point_conjugacy (hd : Algebra.trdeg F M = 1)
    {P Q : (W.baseChange M).toAffine.Point} (hp : Moves F P) (hq : Moves F Q) :
    ∃ σ : M →ₐ[F] M, Point.map σ P = Q := by
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨w,hw,hq⟩ := hq
  cases P with
  | zero => contradiction
  | @some a b ha =>
    cases Q with
    | zero => contradiction
    | @some c d hc =>
      obtain rfl : a = x := Option.some.inj hx
      obtain rfl : c = w := Option.some.inj hw
      obtain ⟨σ,hσ,hσ'⟩ := point_transport hd hp hq ha hc
      exact ⟨σ,by rw [Point.map_some,Point.some.injEq]; exact ⟨hσ,hσ'⟩⟩

def Projects {V : WeierstrassCurve M} (P : Label → V.toAffine.Point)
    (x : Label → M) : Prop :=
  ∃ y : Label → M, ProjectivePair x y ∧ ∀ i, axis (P i) = some (y i)

theorem moves_first (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {P : Label → (W.baseChange M).toAffine.Point}
    (hdiff : ∀ i, ¬ Moves F (P i-P 0)) (hp : Projects P x)
    (hx : ∃ i, Transcendental F (normalized x i)) : Moves F (P 0) := by
  by_contra hn
  obtain ⟨i,hi⟩ := hx
  obtain ⟨y,hxy,hy⟩ := hp
  rw [← hxy.normalized_eq] at hi
  obtain ⟨σ,hσ⟩ := scalar_movement hd hi
  have he (j) : σ (y j) = y j := by
    have hh := fixes hf (hdiff j) σ
    rw [map_sub,fixes hf hn σ,sub_left_inj] at hh
    have hu : axis (Point.map σ (P j)) = Option.map σ (axis (P j)) := by
      cases P j <;> rfl
    rw [hh,hy,Option.map_some] at hu
    exact (Option.some.inj hu).symm
  exact hσ (by simp only [normalized,cross,map_div₀,map_mul,map_sub,he])

theorem synchronize (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {P Q : Label → (W.baseChange M).toAffine.Point}
    (he : ∀ i, P i-P 0 = Q i-Q 0)
    (hdiff : ∀ i, ¬ Moves F (P i-P 0))
    (hp : Projects P x) (hq : Projects Q t)
    (hx : ∃ i, Transcendental F (normalized x i))
    (ht : ∃ i, Transcendental F (normalized t i)) :
    ∃ σ : M →ₐ[F] M, ProjectivePair t (σ ∘ x) := by
  have hv := moves_first hd hf hdiff hp hx
  have hw := moves_first hd hf (fun i => by rw [← he]; exact hdiff i) hq ht
  obtain ⟨σ,hσ⟩ := point_conjugacy hd hv hw
  obtain ⟨y,hxy,hy⟩ := hp
  obtain ⟨z,htz,hz⟩ := hq
  have ha : σ ∘ y = z := by
    funext j
    have hh := fixes hf (hdiff j) σ
    rw [map_sub,hσ,he j,sub_left_inj] at hh
    have hu : axis (Point.map σ (P j)) = Option.map σ (axis (P j)) := by
      cases P j <;> rfl
    rw [hh,hz,hy,Option.map_some] at hu
    exact (Option.some.inj hu).symm
  refine ⟨σ,htz.trans ?_⟩
  rw [← ha]
  exact hxy.symm.map σ.toRingHom

end Septic.Cubic
