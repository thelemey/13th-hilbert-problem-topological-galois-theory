import Septic.TorusInitial

/-! Записка 60. §3. Для каждого характера точного конечного действия существует ненулевая собственная функция. -/
namespace Septic.Cost
open Finset Torus
open scoped Classical
variable {k D B : Type} [Field k] [Field D] [Algebra k D] [CommGroup B]
    {τ : B →* (D ≃ₐ[k] D)} {V : ValuationSubring D} {χ ψ : B →* kˣ} {z u : Dˣ}

def HasWeight (τ : B →* (D ≃ₐ[k] D)) (χ : B →* kˣ) (z : Dˣ) : Prop :=
  ∀ g, τ g z.val = algebraMap k D (χ g).val * z.val

theorem all_characters [Finite B] (ht : Function.Injective τ) (χ : B →* kˣ) :
    ∃ z, HasWeight τ χ z := by
  letI := Fintype.ofFinite B
  have hi : LinearIndependent D (fun g : B => (τ g : D → D)) :=
    (linearIndependent_monoidHom D D).comp
      (fun g : B => (τ g).toAlgHom.toRingHom.toMonoidHom)
      (fun _ _ he => ht (AlgEquiv.ext fun x => DFunLike.congr_fun he x))
  let a (g : B) := algebraMap k D ((χ g)⁻¹).val
  have hh : ∃ t : D, ∑ g, a g * τ g t ≠ 0 := by
    by_contra! h
    have hz : ∀ g, a g = 0 := by
      apply Fintype.linearIndependent_iff.mp hi a
      funext t
      rw [Finset.sum_apply]
      simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h t
    exact (map_ne_zero _).mpr (Units.ne_zero ((χ 1)⁻¹)) (hz 1)
  obtain ⟨t,hn⟩ := hh
  let f (g : B) := a g * τ g t
  refine ⟨Units.mk0 (∑ g, f g) hn,fun h => ?_⟩
  change τ h (∑ g, f g) = algebraMap k D (χ h).val * ∑ g, f g
  rw [map_sum,← Equiv.sum_comp (Equiv.mulLeft h) f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  change τ h (a g * τ g t) = _ * (a (h*g) * τ (h*g) t)
  rw [map_mul,map_mul τ,AlgEquiv.mul_apply,← mul_assoc]
  congr 1
  unfold a
  rw [(τ h).commutes,← map_mul,← Units.val_mul,map_mul,mul_inv,← mul_assoc,
    mul_inv_cancel,one_mul]

theorem HasWeight.mul (hz : HasWeight τ χ z) (hu : HasWeight τ ψ u) :
    HasWeight τ (χ*ψ) (z*u) := by
  intro g
  rw [Units.val_mul,map_mul,hz,hu,MonoidHom.mul_apply,Units.val_mul,map_mul]
  ring

theorem HasWeight.inv (hz : HasWeight τ χ z) : HasWeight τ χ⁻¹ z⁻¹ := by
  intro g
  rw [Units.val_inv_eq_inv_val,map_inv₀,hz,MonoidHom.inv_apply,Units.val_inv_eq_inv_val,
    map_inv₀,mul_inv]

end Septic.Cost
