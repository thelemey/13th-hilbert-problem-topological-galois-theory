import Septic.TorusGroup
import Septic.TorusRoute
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 57. §2. Ограничение знакового характера на стабилизатор и его реализация на орбите. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}

def pointStab (σ : G →* (Ω ≃ₐ[k] Ω)) (z : Ω) : Subgroup G where
  carrier := {g | σ g z = z}
  one_mem' := by change σ 1 z = z;rw [map_one];rfl
  mul_mem' := by
    intro g h (hg : σ g z = z) (hh : σ h z = z)
    change σ (g*h) z = z
    rw [map_mul,AlgEquiv.mul_apply,hh,hg]
  inv_mem' := by
    intro g (hg : σ g z = z)
    change σ g⁻¹ z = z
    apply (σ g).injective
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,hg]
    rfl

abbrev Orbit (σ : G →* (Ω ≃ₐ[k] Ω)) (z : Ω) :=
  Set.range fun g => σ g z

def orbitPerm (σ : G →* (Ω ≃ₐ[k] Ω)) (z : Ω) (g : G) : Equiv.Perm (Orbit σ z) where
  toFun := fun x => ⟨σ g x.val,by
    obtain ⟨h,hh⟩ := x.property
    exact ⟨g*h,by change σ h z = _ at hh;change σ _ z = _;rw [map_mul,AlgEquiv.mul_apply,hh]⟩⟩
  invFun := fun x => ⟨σ g⁻¹ x.val,by
    obtain ⟨h,hh⟩ := x.property
    exact ⟨g⁻¹*h,by change σ h z = _ at hh;change σ _ z = _;rw [map_mul,AlgEquiv.mul_apply,hh]⟩⟩
  left_inv := fun x => Subtype.ext (show σ g⁻¹ (σ g x.val) = x.val by
    rw [← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one];rfl)
  right_inv := fun x => Subtype.ext (show σ g (σ g⁻¹ x.val) = x.val by
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl)

theorem orbit_label (χ : G → ZMod 2) (hm : ∀ g h, χ (g*h) = χ g + χ h)
    (ht : ∀ g ∈ pointStab σ z, χ g = 0) :
    ∃ c : Orbit σ z → ZMod 2, ∀ g a, c (orbitPerm σ z g a) = χ g + c a := by
  have hh (a : Orbit σ z) : ∃ g, σ g z = a.val := a.property
  choose r hr using hh
  refine ⟨fun a => χ (r a),fun g a => ?_⟩
  let b := orbitPerm σ z g a
  have hs : (g*r a)⁻¹*r b ∈ pointStab σ z := by
    change σ _ z = z
    rw [map_mul,AlgEquiv.mul_apply,hr,show b.val = σ (g*r a) z by
      rw [map_mul,AlgEquiv.mul_apply,hr];rfl,← AlgEquiv.mul_apply,← map_mul,
      inv_mul_cancel,map_one]
    rfl
  have he := hm (g*r a) ((g*r a)⁻¹*r b)
  rw [mul_inv_cancel_left,ht _ hs,add_zero,hm] at he
  exact he

theorem weighted_power {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Ω)
    (hf : Function.Injective f) (s : ι → Ω) (hs : ∀ i, s i ≠ 0) :
    ∃ j : ℕ, (∑ i, s i * f i ^ j) ≠ 0 := by
  by_contra! h
  let e := (Fintype.equivFin ι).symm
  have he : s ∘ e = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hf.comp e.injective)
    intro i
    exact (e.sum_comp (fun j => s j * f j ^ i.val)).trans (h _)
  let a := Classical.arbitrary ι
  exact hs (e (e.symm a)) (congrFun he _)

end Septic.Torus
