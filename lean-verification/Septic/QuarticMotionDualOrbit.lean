import Septic.QuarticMotionDualThird

/-! Записка 62. §6. Достаточность чётных перестановок при наличии нечётной симметрии. -/
namespace Septic.QuarticMotion
open Finset Equiv Equiv.Perm Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem dual_third_orbit [CharZero k] {x : DualThird k} (hx : x ≠ 0) :
    Submodule.span k (Set.range fun p : Perm Label => dualThirdAction k p x) = ⊤ := by
  let W := Submodule.span k (Set.range fun p : Perm Label => dualThirdAction k p x)
  have he : identifyThird k x ≠ 0 := by
    intro h
    apply hx
    apply (identifyThird k).injective
    exact h.trans (map_zero (identifyThird k).toLinearMap).symm
  have hh : Submodule.span k (Set.range fun p : Perm Label =>
      thirdAction k p (identifyThird k x)) ≤ W.comap (identifyThird k).symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change (identifyThird k).symm (thirdAction k p (identifyThird k x)) ∈ W
    rw [← identify_action,LinearEquiv.symm_apply_apply]
    exact Submodule.subset_span (Set.mem_range_self p)
  rw [third_orbit he] at hh
  apply top_unique
  intro v _
  have hm : (identifyThird k).symm (identifyThird k v) ∈ W := hh (show identifyThird k v ∈ (⊤ : Submodule k _) from Submodule.mem_top)
  rwa [LinearEquiv.symm_apply_apply] at hm

theorem dual_third_mul (k : Type) [Field k] (p q : Perm Label) (x : DualThird k) :
    dualThirdAction k (p*q) x = dualThirdAction k q (dualThirdAction k p x) := by
  apply (identifyThird k).injective
  simp only [identify_action,third_mul,Module.End.mul_apply]

theorem dual_even_orbit [CharZero k] {x : DualThird k} (hx : x ≠ 0) {s : Perm Label}
    (hs : Perm.sign s = -1) (he : dualThirdAction k s x = x) :
    Submodule.span k (Set.range fun p : A7 => dualThirdAction k p.val x) = ⊤ := by
  apply top_unique
  rw [← dual_third_orbit hx]
  apply Submodule.span_mono
  rintro _ ⟨p,rfl⟩
  rcases Int.units_eq_one_or (Perm.sign p) with hp|hp
  · exact ⟨⟨p,mem_alternatingGroup.mpr hp⟩,rfl⟩
  have hsp : s*p ∈ alternatingGroup Label :=
    mem_alternatingGroup.mpr (by rw [map_mul,hp,hs,neg_mul_neg,one_mul])
  exact ⟨⟨s*p,hsp⟩,(dual_third_mul k s p x).trans (congrArg (dualThirdAction k p) he)⟩

end Septic.QuarticMotion
