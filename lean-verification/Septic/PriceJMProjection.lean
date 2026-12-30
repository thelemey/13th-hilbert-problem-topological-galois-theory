import Septic.PriceJointIndependent
import Mathlib.LinearAlgebra.Projection

/-! Записка 58. §8. Усреднение проекции и отсутствие присоединённых векторов. -/
namespace Septic.Price
open Submodule Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}

def commuting (ρ : G →* Module.End k V) (T : Module.End k V) : Subgroup G where
  carrier := {g | Commute (ρ g) T}
  one_mem' := by change Commute (ρ 1) T;rw [map_one];exact Commute.one_left _
  mul_mem' := by
    intro x y hx hy
    change Commute (ρ (x*y)) T
    rw [map_mul]
    exact Commute.mul_left hx hy
  inv_mem' := by
    intro x hx
    change Commute (ρ x) T at hx
    change ρ x⁻¹ * T = T * ρ x⁻¹
    calc
      _ = ρ x⁻¹ * (T * ρ x) * ρ x⁻¹ := by
        rw [mul_assoc, mul_assoc, ← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← hx.eq,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem averaged [Finite G] [CharZero k] (ρ : G →* Module.End k V) (T : Module.End k V)
    (a : k) : ∃ P : Module.End k V, (∀ g, Commute (ρ g) T → Commute (ρ g) P) ∧
      (∀ w, T (P w) = a • P w) ∧ (∀ v, T v = a • v → v ≠ 0 → P v ≠ 0) := by
  let H := commuting ρ T
  letI := Fintype.ofFinite H
  let W := T.eigenspace a
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl W
  let B : H → Module.End k V := fun g => ρ g.val * hU.projection * ρ g.val⁻¹
  have he (g : H) (x : V) (hx : x ∈ W) : ρ g.val x ∈ W := by
    have hg : Commute (ρ g.val) T := g.property
    apply mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply,← hg.eq,Module.End.mul_apply,
      mem_eigenspace_iff.mp hx,map_smul]
  refine ⟨∑ g, B g,?_,?_,?_⟩
  · intro g hg
    let x : H := ⟨g,hg⟩
    change ρ x.val * _ = _ * ρ x.val
    rw [mul_sum,sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun y => ?_)
    change ρ x.val * (ρ y.val * hU.projection * ρ y.val⁻¹) =
      ρ (x.val*y.val) * hU.projection * ρ (x.val*y.val)⁻¹ * ρ x.val
    rw [map_mul,mul_assoc _ (ρ (x.val*y.val)⁻¹),← map_mul ρ (x.val*y.val)⁻¹ x.val,mul_inv_rev,
      mul_assoc y.val⁻¹,inv_mul_cancel,mul_one]
    simp only [mul_assoc]
  · intro w
    apply mem_eigenspace_iff.mp
    rw [LinearMap.sum_apply]
    exact W.sum_mem fun g _ => he g _ (hU.projection_apply_mem _)
  intro v hv hn
  have hf (g : H) : B g v = v := by
    have hw : ρ g.val⁻¹ v ∈ W := he g⁻¹ v (mem_eigenspace_iff.mpr hv)
    change ρ g.val (hU.projection (ρ g.val⁻¹ v)) = v
    rw [show hU.projection (ρ g.val⁻¹ v) = ρ g.val⁻¹ v from
      hU.projection_apply_left ⟨_,hw⟩,← Module.End.mul_apply,← map_mul,
      mul_inv_cancel,map_one,Module.End.one_apply]
  rw [LinearMap.sum_apply,sum_congr rfl (fun g (_ : g ∈ univ) => hf g),sum_const,
    card_univ,← Nat.cast_smul_eq_nsmul k]
  exact smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hn

theorem no_chain [Finite G] [CharZero k] (ρ : G →* Module.End k V)
    (ht : ∀ P : Module.End k V, (∀ g, Commute (ρ g) T → Commute (ρ g) P) → Commute T P)
    (hv : T v = a • v) (hw : T w = a • w - v) (hn : v ≠ 0) : False := by
  obtain ⟨P,hP,he,hf⟩ := averaged ρ T a
  have h := he w
  rw [← Module.End.mul_apply,(ht P hP).eq,Module.End.mul_apply,hw,map_sub,map_smul] at h
  exact hf v hv hn (sub_eq_self.mp h)

end JM

end Septic.Price
