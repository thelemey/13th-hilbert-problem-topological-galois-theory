import Septic.LogSplit
import Septic.SplitLine

/-! Записка 48. Условие ранга один равносильно принадлежности
вектора корней расщеплённому пересечению U. -/
namespace Septic
open Module IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v z : Label → M}

theorem log_overlap [CharZero M] (ht : Algebra.trdeg k M = 3)
    (hi : Function.Injective z) (hn : ∀ i, z i ≠ 0) (hr : crossRank k z = 3)
    {r : M} (hs : r ≠ 0) (he : ∀ i, v i^2 = r*z i) :
    crossRank k v = 1 ↔ v ∈ overlap z (logSpan k z) := by
  have hv (i) : v i ≠ 0 := by
    intro h
    exact mul_ne_zero hs (hn i) (by rw [← he,h]; ring)
  rw [log_test ht hi hn hr hs he,overlap,Submodule.mem_inf,mem_timesSpan]
  apply and_congr_right
  intro _
  have hh : z * (r • fun i => (v i)⁻¹) = v := by
    funext i
    rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_comm (z i),← he]
    have := hv i
    field_simp
  constructor
  · intro hm
    exact ⟨_,Submodule.smul_mem _ r hm,hh⟩
  · rintro ⟨w,hw,h⟩
    have hu : w = r • fun i => (v i)⁻¹ := by
      funext i
      exact mul_left_cancel₀ (hn i) (congrFun (h.trans hh.symm) i)
    rw [hu] at hw
    simpa only [inv_smul_smul₀ hs] using Submodule.smul_mem _ r⁻¹ hw

end Septic
