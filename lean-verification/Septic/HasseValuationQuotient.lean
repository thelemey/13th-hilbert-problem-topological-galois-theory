import Septic.HasseValuationFactor

/-! Записка 55. §6. Достаточно, чтобы все соотношения в характеристике нуль сохранялись при заданной специализации. -/
namespace Septic.HasseWitt
open IsLocalRing
variable {A B M : Type} [CommRing A] [CommRing B] [IsDomain B] [Field M]

theorem quotient_place (g : A →+* M) (e : A →+* B) (he : Function.Surjective e)
    (hk : ∀ a, g a = 0 → e a = 0) :
    ∃ (V : ValuationSubring M) (j : B →+* Resid V), Function.Injective j ∧
      ∀ a, Reduces V (g a) (j (e a)) := by
  let r := g.rangeRestrict
  have hr : Function.Surjective r := g.rangeRestrict_surjective
  let q := RingHom.liftOfSurjective r hr
    (⟨e,fun a ha => hk a (congrArg Subtype.val (show r a = 0 from ha))⟩ :
      {f // RingHom.ker r ≤ RingHom.ker f})
  have hq (a : A) : q (r a) = e a := by
    simp [q,RingHom.liftOfRightInverse_comp_apply]
  have hs : Function.Surjective q := by
    intro b
    obtain ⟨a,rfl⟩ := he b
    exact ⟨r a,hq a⟩
  obtain ⟨V,j,hj,hv⟩ := factor_place g.range.subtype Subtype.val_injective q hs
  refine ⟨V,j,hj,fun a => ?_⟩
  rw [← hq a]
  exact hv (r a)

end Septic.HasseWitt
