import Septic.TorusBoundedSeparator

/-! Записка 57. §2. Подъём инерции с неподвижного поля подгруппы в произвольной конечной группе. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω} [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))

include hc

theorem lift_inertia [Finite G] [Infinite k] (H : Subgroup G) (g : G)
    (hg : ∀ a : Ω, (∀ h ∈ H, σ h a = a) → Reduces V a 0 → Reduces V (σ g a) 0) :
    ∃ h ∈ H, g*h ∈ inertia V σ := by
  letI := Fintype.ofFinite H
  obtain ⟨x,r,hr,hz,hs⟩ := separator (σ:=σ) hc
  let z := ∏ h : H, σ h.val x
  have hh (h : G) (hH : h ∈ H) : σ h z = z := by
    unfold z
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨h,hH⟩ : H)) _ _ fun j => ?_
    change σ h (σ j.val x) = σ (h*j.val) x
    rw [map_mul,AlgEquiv.mul_apply]
  have hu : Reduces V z 0 := by
    have hu := reduces_product (fun h : H => hr h.val)
    have hv : (∏ h : H, r h.val) = 0 := prod_eq_zero (mem_univ (1:H)) hz
    rw [hv] at hu
    exact hu
  have ha := hg z hh hu
  unfold z at ha
  rw [map_prod] at ha
  have hb (h : H) : Reduces V (σ g (σ h.val x)) (r (g*h.val)) := by
    rw [← AlgEquiv.mul_apply,← map_mul]
    exact hr _
  have hp := (reduces_product hb).unique ha
  obtain ⟨h,_,he⟩ := prod_eq_zero_iff.mp hp
  exact ⟨h.val,h.property,Classical.byContradiction fun hn => hs _ hn he⟩

end Septic.Torus
