import Septic.LogDimension
import Septic.LogRescaling

/-! Записка 48, лемма 2, формула (3). Критерий для всех
вариантов знаков, в том числе при общем множителе квадратов. -/
namespace Septic
open Module IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v z : Label → M}

theorem logPlane_le {W : Submodule M (Label → M)} (ho : 1 ∈ W) :
    logPlane v ≤ W ↔ v ∈ W ∧ (fun i => (v i)⁻¹) ∈ W := by
  constructor
  · intro h
    exact ⟨h (mem_logPlane.mpr ⟨0,0,1,by simp⟩),
      h (mem_logPlane.mpr ⟨1,0,0,by simp⟩)⟩
  · rintro ⟨hv,hi⟩ w hw
    obtain ⟨a,b,c,he⟩ := mem_logPlane.mp hw
    have hh := W.add_mem (W.add_mem (W.smul_mem a hi) (W.smul_mem b ho)) (W.smul_mem c hv)
    convert hh using 1
    funext i
    simp [he]

theorem rank_one_log [CharZero M] (ht : Algebra.trdeg k M = 3)
    (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) (hd : finrank M (logSpan k v) = 4) :
    crossRank k v = 1 ↔ v ∈ logSpan k v ∧ (fun i => (v i)⁻¹) ∈ logSpan k v := by
  rw [← logPlane_le (logSpan_one _ _),log_rank ht hi hn,hd]
  have hp := logPlane_rank hi hn
  constructor
  · intro he
    have he' := congrArg Cardinal.toNat he
    simp at he'
    have hh : logSpan k v ⊓ logPlane v = logPlane v :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    exact hh ▸ (show logSpan k v ⊓ logPlane v ≤ logSpan k v from inf_le_left)
  · intro h
    rw [inf_eq_right.mpr h,hp]
    norm_num

theorem log_test [CharZero M] (ht : Algebra.trdeg k M = 3)
    (hi : Function.Injective z) (hn : ∀ i, z i ≠ 0) (hr : crossRank k z = 3)
    {r : M} (hs : r ≠ 0) (he : ∀ i, v i^2 = r*z i) :
    crossRank k v = 1 ↔ v ∈ logSpan k z ∧ (fun i => (v i)⁻¹) ∈ logSpan k z := by
  have hv : Function.Injective v := by
    intro i j h
    apply hi
    apply mul_left_cancel₀ hs
    rw [← he,← he,h]
  have hv' (i) : v i ≠ 0 := by
    intro h
    exact mul_ne_zero hs (hn i) (by rw [← he,h]; ring)
  have hw := logSpan_root k hs hn he
  rw [rank_one_log ht hv hv' (hw.symm ▸ logSpan_four ht hi hn hr),hw]

end Septic
