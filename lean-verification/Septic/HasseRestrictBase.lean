import Septic.HasseRestrictPlace

/-! Записка 55. §6. Остаточное поле базы и подъёмы рациональных функций сохраняются после ограничения на промежуточное поле. -/
namespace Septic.HasseWitt
open IsLocalRing IntermediateField
open scoped IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {W : ValuationSubring Ω} {V : ValuationSubring M} {j : Resid V →+* Resid W}
variable {K k : Type} [Field K] [Field k] [Algebra K M] [Algebra K Ω] [IsScalarTower K M Ω]
    [Algebra k (Resid W)] {s : Resid V} {t : Resid W} (h : ExtendsPlace V W j)

include h

theorem ExtendsPlace.lift_constants (hl : BaseLifts K k⟮t⟯ W) :
    ∃ f : k →+* Resid V, ∀ b, j (f b) = algebraMap k (Resid W) b := by
  apply lift_subfield j
  intro b
  obtain ⟨a,ha⟩ := hl (algebraMap k k⟮t⟯ b)
  rw [IsScalarTower.algebraMap_apply K M Ω] at ha
  obtain ⟨u,_,hu⟩ := h.preimage ha
  exact ⟨u,hu⟩

theorem ExtendsPlace.restrict_base [Algebra k (Resid V)]
    (hj : ∀ b, j (algebraMap k (Resid V) b) = algebraMap k (Resid W) b)
    (hs : j s = t) (ht : Transcendental k t)
    (hb : BaseResidue K k⟮t⟯ W) (hl : BaseLifts K k⟮t⟯ W) :
    Transcendental k s ∧ BaseResidue K k⟮s⟯ V ∧ BaseLifts K k⟮s⟯ V := by
  let i : Resid V →ₐ[k] Resid W := { j with commutes' := hj }
  have he : k⟮s⟯.map i = k⟮t⟯ := by
    rw [adjoin_map,Set.image_singleton,show i s = t from hs]
  refine ⟨fun ha => ht (hs ▸ ha.algHom i),?_,?_⟩
  · intro a b ha
    have hu := h.map ha
    rw [← IsScalarTower.algebraMap_apply K M Ω] at hu
    obtain ⟨c,hc⟩ := hb _ _ hu
    have hm : i b ∈ k⟮s⟯.map i := by
      rw [he]
      exact hc ▸ c.property
    obtain ⟨d,hd,hd'⟩ := hm
    exact ⟨⟨d,hd⟩,i.injective hd'⟩
  intro b
  have hm : i b.val ∈ k⟮t⟯ := by
    rw [← he]
    exact ⟨_,b.property,rfl⟩
  obtain ⟨a,ha⟩ := hl ⟨_,hm⟩
  rw [IsScalarTower.algebraMap_apply K M Ω] at ha
  exact ⟨a,h.descend ha⟩

end Septic.HasseWitt
