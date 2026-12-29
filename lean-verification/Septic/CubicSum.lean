import Septic.CubicReduction

/-! Записка 49, §6. Критерий нулевой суммы конечных точек
на кубике по степени нормы. Разрешены произвольные повторения.
Кратности выражены произведением идеалов, а не их пересечением. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine CoordinateRing
open scoped Classical
variable {M : Type} [Field M] {W : WeierstrassCurve M} {ι : Type}

theorem point_proper {x y : M} (h : W.toAffine.Nonsingular x y) :
    atPoint (Point.some h) ≠ ⊤ := by
  intro he
  let I := XYIdeal W.toAffine x (C y)
  have ho : (1 : W.toAffine.CoordinateRing) ∈ I := by
    change I = ⊤ at he
    rw [he]
    trivial
  have hh : (1 : W.toAffine.CoordinateRing ⧸ I) = 0 := by
    rw [← map_one (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact ho
  have hv := congrArg (quotientXYIdealEquiv h.1) hh
  simp at hv

theorem reduce_points (s : Finset ι) (P : ι → W.toAffine.Point)
    {I : Ideal W.toAffine.CoordinateRing} {f : W.toAffine.CoordinateRing}
    (hf : f ≠ 0) (hm : f ∈ (∏ i ∈ s, atPoint (P i))*I) :
    ∃ g : W.toAffine.CoordinateRing, g ≠ 0 ∧ g ∈ atPoint (∑ i ∈ s, P i)*I ∧
      weight g + ∑ i ∈ s, finiteCount (P i) = weight f + finiteCount (∑ i ∈ s, P i) := by
  induction s using Finset.induction_on generalizing I f with
  | empty =>
    rw [Finset.prod_empty] at hm
    simp only [Finset.sum_empty]
    exact ⟨f,hf,hm,rfl⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_comm (atPoint (P i)),mul_assoc] at hm
    obtain ⟨g,hg,hg',he⟩ := ih hf hm
    rw [← mul_assoc,mul_comm _ (atPoint (P i))] at hg'
    obtain ⟨u,hu,hu',hd⟩ := pair_reduction (P i) (∑ j ∈ s, P j) hg hg'
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨u,hu,hu',?_⟩
    omega

theorem sum_zero (s : Finset ι) (P : ι → W.toAffine.Point)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) (hm : f ∈ ∏ i ∈ s, atPoint (P i))
    (hd : weight f ≤ ∑ i ∈ s, finiteCount (P i)) :
    ∑ i ∈ s, P i = 0 ∧ weight f = ∑ i ∈ s, finiteCount (P i) := by
  obtain ⟨g,hg,hg',he⟩ := reduce_points s P (I := 1) hf (by rwa [mul_one])
  rw [mul_one] at hg'
  cases hs : (∑ i ∈ s, P i) with
  | zero =>
    rw [hs] at he
    change weight g + _ = weight f + 0 at he
    exact ⟨rfl,by omega⟩
  | @some x y h =>
    rw [hs] at hg' he
    change weight g + _ = weight f + 1 at he
    have hn : weight g ≠ 1 := natDegree_norm_ne_one g
    have hu := weight_unit hg (by omega)
    exact (point_proper h (Ideal.eq_top_of_isUnit_mem _ hg' hu)).elim

end Septic.Cubic
