import Septic.WildIrreducible
import Septic.WildUnramified
import Septic.WildExponents

/-! Записка 56. §3. Простые полюса сохраняются и обеспечивают строгое неравенство для дифференты. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open Polynomial IntermediateField
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
variable [IsScalarTower k K L] [IsAlgClosed k] [CharP K 17] (h : CurveField k K)

structure SimplePoles (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] (b : K) : Prop where
  exists_pole : ∃ v : Valuation K ℤᵐ⁰, CurvePlace k v ∧ 1 < v b
  simple : ∀ v : Valuation K ℤᵐ⁰, CurvePlace k v → 1 < v b → placeOrder v b = -1

variable (hb : SimplePoles k b)
include hb

omit [CharP K 17] [IsAlgClosed k] in
theorem SimplePoles.shift (a : k) : SimplePoles k (b + algebraMap k K a) := by
  constructor
  · obtain ⟨v,hv,hp⟩ := hb.exists_pole
    exact ⟨v,hv,by rw [v.map_add_eq_of_lt_left ((hv.2 a).trans_lt hp)];exact hp⟩
  intro v hv hp
  have hh : 1 < v b := lt_of_not_ge fun h => hp.not_ge (v.map_add_le h (hv.2 a))
  rw [placeOrder,v.map_add_eq_of_lt_left ((hv.2 a).trans_lt hh)]
  exact hb.simple v hv hh

include h

theorem SimplePoles.irreducible : Irreducible (stepPoly b) := by
  obtain ⟨v,hv,hp⟩ := hb.exists_pole
  exact step_irreducible h hv (Or.inl (hb.simple v hv hp))

theorem SimplePoles.below (hw : CurvePlace k w) (hp : 1 < w (algebraMap K L b)) :
    ∃ v, CurvePlace k v ∧ AbovePlace v w ∧ 1 < v b := by
  obtain ⟨u,hu,hu'⟩ := hb.exists_pole
  have hn : b ≠ 0 := by rintro rfl;simp at hu'
  have ht : UniformizerAt u b⁻¹ := ⟨inv_ne_zero hn,by rw [inv_order,hb.simple u hu hu'];decide⟩
  let W := w.comap (algebraMap K L)
  have hc (a : k) : W (algebraMap k K a) ≤ 1 := by
    change w (algebraMap K L (algebraMap k K a)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact hw.2 a
  obtain ⟨v,hv,ha,_⟩ := normalize h hc (uniformizer_outside k ht)
    (by rw [W.map_inv];exact inv_lt_one_of_one_lt₀ hp)
  exact ⟨v,hv,ha,lt_of_not_ge fun hh => hp.not_ge (ha.integral b hh)⟩

variable [CharP L 17] [FiniteDimensional K L] [IsGalois K L] (H : CurveField k L)
include hz hg H

theorem SimplePoles.up : SimplePoles k z := by
  constructor
  · obtain ⟨v,hv,hp⟩ := hb.exists_pole
    obtain ⟨w,hw,ha⟩ := extend_place H hv
    exact ⟨w,hw,(step_order hz hv ha hp).1⟩
  intro w hw hp
  obtain ⟨v,hv,ha,hh⟩ := hb.below h hw ((step_pole hz).mp hp)
  have he := hb.simple v hv hh
  exact (step_ramified hz hg hv hw ha (Or.inl he)).2.1.trans he

theorem SimplePoles.small : SmallDifferent k K L := by
  intro v w hv hw ha δ hδ
  rcases le_or_gt (v b) 1 with hp|hp
  · have he := unramified hz hg H hv hw ha hp
    rw [different_zero H hw hδ he,he]
    decide
  have hh := hb.simple v hv hp
  have he := (step_ramified hz hg hv hw ha (Or.inl hh)).1
  rw [different_pole h H hz hg hv hw ha hδ (Or.inl hh),hh,he]
  decide

end Septic.Wild
