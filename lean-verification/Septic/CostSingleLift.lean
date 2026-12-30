import Septic.CostCombineSmall

/-! Записка 60. §2. Произведение различных сопряжённых даёт продолжение с предписанным нулевым вычетом. -/
namespace Septic.Cost
open Finset Torus IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K : IntermediateField k Ω}
    [IsGalois K Ω] {V : ValuationSubring Ω}
open HasseWitt
variable [Algebra k (Resid V)] [Infinite k]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))

include hc

theorem single_lift (H : Subgroup (Ω ≃ₐ[K] Ω)) (g : Ω ≃ₐ[K] Ω)
    (hg : ∀ a ∈ fixedField H, Reduces V a 0 → Reduces V (g a) 0)
    (x : Ω) (hx : Reduces V x 0) :
    ∃ h : H, Reduces V ((g * h.val) x) 0 := by
  obtain ⟨z,hz,hb⟩ := bounded_conjugates hc K x hx
  let T := Set.range fun h : H => h.val z
  haveI : Finite T := (finite_conjugates K z).subset
    (by rintro _ ⟨h,rfl⟩;exact ⟨h.val,rfl⟩)
  letI := Fintype.ofFinite T
  have ht (h : H) (a : T) : h.val a.val ∈ T := by
    obtain ⟨u,hu⟩ := a.property
    exact ⟨h*u,congrArg h.val hu⟩
  let p := ∏ a : T, a.val
  have hp : p ∈ fixedField H := by
    apply (mem_fixedField_iff _ _).mpr
    intro h hh
    let l : T → T := fun a => ⟨h a.val,ht ⟨h,hh⟩ a⟩
    have hl : Function.Injective l := fun _ _ he => Subtype.ext (h.injective (congrArg Subtype.val he))
    unfold p
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.ofBijective l (⟨hl,Finite.injective_iff_surjective.mp hl⟩)) _ _
      (fun _ => rfl)
  choose h hs using fun a : T => a.property
  choose r hr he using hb
  have ha (a : T) : Reduces V a.val (r (h a).val) := hs a ▸ hr (h a).val
  have hu := reduces_product ha
  have hm : (∏ a : T, r (h a).val) = 0 := by
    let b : T := ⟨z,1,rfl⟩
    exact prod_eq_zero (mem_univ b) ((ha b).unique hz)
  rw [hm] at hu
  have hw := hg p hp hu
  unfold p at hw
  rw [map_prod] at hw
  have hq (a : T) : Reduces V (g a.val) (r (g * (h a).val)) := by
    have hd := hr (g * (h a).val)
    rwa [AlgEquiv.mul_apply,show (h a).val z = a.val from hs a] at hd
  obtain ⟨a,_,h₀⟩ := prod_eq_zero_iff.mp ((reduces_product hq).unique hw)
  exact ⟨h a,(he _).mp h₀⟩

end Septic.Cost
