import Septic.CubicSum
import Septic.RootLabels

/-! Записка 49, равенство (4). Достаточно функции веса не выше 11
в семи идеалах с учётом четвёртой степени идеала точки −Qₓ. -/
namespace Septic.Cubic
open WeierstrassCurve Affine
open scoped Classical
variable {M : Type} [Field M] {W : WeierstrassCurve M}

theorem finite_count_one {P : W.toAffine.Point} (h : P ≠ 0) : finiteCount P = 1 := by
  cases P with
  | zero => exact (h rfl).elim
  | some => rfl

theorem seven_four (P : Label → W.toAffine.Point) (Q : W.toAffine.Point)
    (hp : ∀ i, P i ≠ 0) (hq : Q ≠ 0)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0)
    (hm : f ∈ (∏ i, atPoint (P i)) * atPoint (-Q)^4) (hd : weight f ≤ 11) :
    ∑ i, P i = (4:ℕ) • Q ∧ weight f = 11 := by
  let R : Label ⊕ Fin 4 → W.toAffine.Point := Sum.elim P (fun _ => -Q)
  have he : (∏ i, atPoint (R i)) = (∏ i, atPoint (P i)) * atPoint (-Q)^4 := by
    rw [Fintype.prod_sum_type]
    simp [R]
  have hc : ∑ i, finiteCount (R i) = 11 := by
    rw [Fintype.sum_sum_type]
    simp [R,finite_count_one (neg_ne_zero.mpr hq),fun i => finite_count_one (hp i),Label]
  obtain ⟨hs,hn⟩ := sum_zero Finset.univ R hf (by rwa [he]) (by rwa [hc])
  rw [hc] at hn
  rw [Fintype.sum_sum_type] at hs
  simp [R] at hs
  exact ⟨eq_neg_of_add_eq_zero_left hs |>.trans (by simp),hn⟩

end Septic.Cubic
