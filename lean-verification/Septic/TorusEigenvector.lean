import Septic.TorusOrbit

/-! Записка 57. §2. Ненулевой собственный вектор, алгебраический над полем аргументов данного шага. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}

def Fixes (σ : G →* (Ω ≃ₐ[k] Ω)) (E : IntermediateField k Ω) : Prop :=
  ∀ g, ∀ a ∈ E, σ g a = a

theorem eigenvector [Finite G] (hd : Fixes σ D) (hz : IsAlgebraic D z)
    (χ : G → ZMod 2) (hm : ∀ g h, χ (g*h) = χ g + χ h)
    (ht : ∀ g ∈ pointStab σ z, χ g = 0) :
    ∃ a : Ω, a ≠ 0 ∧ IsAlgebraic D a ∧ ∀ g, σ g a = signed (χ g) a := by
  letI : Nonempty (Orbit σ z) := ⟨⟨_,Set.mem_range_self (1:G)⟩⟩
  letI := Fintype.ofFinite (Orbit σ z)
  obtain ⟨c,hc⟩ := orbit_label χ hm ht
  let w (a : Orbit σ z) := signed (c a) (1:Ω)
  have hw (a) : w a ≠ 0 := by unfold w signed;split <;> simp
  obtain ⟨j,hj⟩ := weighted_power (fun a : Orbit σ z => a.val) Subtype.val_injective w hw
  refine ⟨_,hj,mem_algebraicClosure_iff.mp ?_,fun g => ?_⟩
  · let A := algebraicClosure D Ω
    apply A.sum_mem
    intro a _
    refine A.mul_mem ((signed_mem _).mpr A.one_mem) (pow_mem ?_ _)
    obtain ⟨g,hg⟩ := a.property
    change σ g z = _ at hg
    rw [← hg]
    exact mem_algebraicClosure_iff.mpr (transport_algebraic (σ g).toRingEquiv.toRingHom
      (fun r : D => by
        change IsAlgebraic D (σ g r.val)
        rw [hd g r.val r.property]
        exact algebraic_mem_of r.property) hz)
  · let f : Orbit σ z → Ω := fun a => w a * a.val ^ j
    change σ g (∑ a, f a) = signed (χ g) (∑ a, f a)
    rw [map_sum]
    conv_rhs => rw [← Equiv.sum_comp (orbitPerm σ z g) f]
    have he (a : Orbit σ z) : σ g (f a) = signed (χ g) (f (orbitPerm σ z g a)) := by
      unfold f w
      rw [map_mul,map_pow,hc,signed_add]
      change _ = signed _ (signed _ (signed _ 1) * (σ g a.val) ^ j)
      unfold signed
      split_ifs <;> simp
    simp_rw [he]
    unfold signed
    split <;> simp

end Septic.Torus
