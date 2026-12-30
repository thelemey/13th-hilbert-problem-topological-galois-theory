import Septic.TorusEigenvector
import Septic.TorusCyclicChar

/-! Записка 57. §2. Собственный вектор для любого циклического характера, исчезающего на стабилизаторе. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω} {p : ℕ} (ξ : RootCharacter k p)

theorem cyclic_label (χ : G → ZMod p) (hm : ∀ g h, χ (g*h) = χ g + χ h)
    (ht : ∀ g ∈ pointStab σ z, χ g = 0) :
    ∃ c : Orbit σ z → ZMod p, ∀ g a, c (orbitPerm σ z g a) = χ g + c a := by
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

theorem cyclic_vector [Finite G] (hd : Fixes σ D) (hz : IsAlgebraic D z)
    (χ : G → ZMod p) (hm : ∀ g h, χ (g*h) = χ g + χ h)
    (ht : ∀ g ∈ pointStab σ z, χ g = 0) :
    ∃ a : Ω, a ≠ 0 ∧ IsAlgebraic D a ∧ ∀ g, σ g a = algebraMap k Ω (ξ.val (χ g)) * a := by
  letI : Nonempty (Orbit σ z) := ⟨⟨_,Set.mem_range_self (1:G)⟩⟩
  letI := Fintype.ofFinite (Orbit σ z)
  obtain ⟨c,hc⟩ := cyclic_label χ hm ht
  let w (a : Orbit σ z) := algebraMap k Ω (ξ.val (-c a))
  have hw (a) : w a ≠ 0 := (ξ.lift Ω).nonzero _
  obtain ⟨j,hj⟩ := weighted_power (fun a : Orbit σ z => a.val) Subtype.val_injective w hw
  refine ⟨_,hj,mem_algebraicClosure_iff.mp ?_,fun g => ?_⟩
  · let A := algebraicClosure D Ω
    apply A.sum_mem
    intro a _
    refine A.mul_mem ((A.restrictScalars k).algebraMap_mem _) (pow_mem ?_ _)
    obtain ⟨g,hg⟩ := a.property
    change σ g z = _ at hg
    rw [← hg]
    exact mem_algebraicClosure_iff.mpr (transport_algebraic (σ g).toRingEquiv.toRingHom
      (fun r : D => by
        change IsAlgebraic D (σ g r.val)
        rw [hd g r.val r.property]
        exact algebraic_mem_of r.property) hz)
  · let f : Orbit σ z → Ω := fun a => w a * a.val ^ j
    change σ g (∑ a, f a) = algebraMap k Ω (ξ.val (χ g)) * (∑ a, f a)
    rw [map_sum]
    conv_rhs => rw [← Equiv.sum_comp (orbitPerm σ z g) f,mul_sum]
    apply sum_congr rfl
    intro a _
    unfold f w
    rw [map_mul,map_pow,(σ g).commutes,hc,← mul_assoc,← map_mul,← ξ.add,
      show χ g + -(χ g + c a) = -c a by abel]
    rfl

end Septic.Torus
