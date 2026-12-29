import Septic.HasseBranchWeight

/-! Записка 55. §4. Естественный изоморфизм внешней степени инвариантов с инвариантами внешней степени. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch
variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ} (a : ι)

noncomputable def liftExt (k : Type) [Field k] (r : ℕ) :
    Ext k⟦X⟧ ι r →ₛₗ[(ram k).toRingHom] Ext k⟦X⟧ ι r :=
  (coordinates k⟦X⟧ ι r).symm.toLinearMap.comp
    ((lift (hasLine a) k).comp (coordinates k⟦X⟧ ι r).toLinearMap)

noncomputable def deckExt (k : Type) [Field k] (r : ℕ) :
    Ext k⟦X⟧ ι r →ₛₗ[rescale (-1:k)] Ext k⟦X⟧ ι r :=
  (coordinates k⟦X⟧ ι r).symm.toLinearMap.comp
    ((deck (hasLine a) k).comp (coordinates k⟦X⟧ ι r).toLinearMap)

theorem lift_pure (v : Fin r → ι → k⟦X⟧) :
    liftExt a k r (exteriorPower.ιMulti k⟦X⟧ r v) =
      exteriorPower.ιMulti k⟦X⟧ r (lift (· = a) k ∘ v) :=
  (coordinates k⟦X⟧ ι r).symm_apply_eq.mpr (lift_wedge_coords a v).symm

theorem deck_pure (v : Fin r → ι → k⟦X⟧) :
    deckExt a k r (exteriorPower.ιMulti k⟦X⟧ r v) =
      exteriorPower.ιMulti k⟦X⟧ r (deck (· = a) k ∘ v) :=
  (coordinates k⟦X⟧ ι r).symm_apply_eq.mpr (deck_wedge_coords a v).symm

theorem lift_ext_inj : Function.Injective (liftExt a k r) :=
  (coordinates k⟦X⟧ ι r).symm.injective.comp
    ((lift_inj (hasLine a)).comp (coordinates k⟦X⟧ ι r).injective)

theorem invariant_lift (x : Ext k⟦X⟧ ι r) : deckExt a k r (liftExt a k r x) = liftExt a k r x := by
  simp only [deckExt,liftExt,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,deck_lift]

variable [CharP k 17]

theorem invariant_criterion (y : Ext k⟦X⟧ ι r) :
    deckExt a k r y = y ↔ ∃! x, liftExt a k r x = y := by
  constructor
  · intro h
    let C := coordinates k⟦X⟧ ι r
    have hh : deck (hasLine a) k (C y) = C y := C.symm_apply_eq.mp h
    obtain ⟨v,hv,_⟩ := descends (hasLine a) _ hh
    have he : liftExt a k r (C.symm v) = y := by
      apply C.symm_apply_eq.mpr
      change lift (hasLine a) k (C (C.symm v)) = C y
      rw [C.apply_symm_apply,hv]
    exact ⟨_,he,fun _ h' => lift_ext_inj a (h'.trans he.symm)⟩
  rintro ⟨x,rfl,_⟩
  exact invariant_lift a x

noncomputable def invariantEquiv (k : Type) [Field k] [CharP k 17] (r : ℕ) :
    Ext k⟦X⟧ ι r ≃ {y | deckExt a k r y = y} :=
  Equiv.ofBijective (fun x => ⟨liftExt a k r x,invariant_lift a x⟩)
    ⟨fun _ _ h => lift_ext_inj a (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx,_⟩ := (invariant_criterion a _).mp y.property
      exact ⟨x,Subtype.ext hx⟩⟩


end Branch

end Septic.HasseWitt
