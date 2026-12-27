import Septic.PairAction

/-! Записка 44, §9. Если все чётные перестановки реализуются
при фиксированных p и q, то поле K(p,q) пересекается с полем
разложения в точности по K. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {p q a b c : Ω} {x : Label → Ω}

theorem fix_septic_coefficients (hx : RootLabels a b c x) (σ : Ω ≃ₐ[k] Ω)
    (e : Equiv.Perm Label) (he : ∀ i, σ (x i) = x (e i)) :
    σ a = a ∧ σ b = b ∧ σ c = c := by
  have hh (i : Label) : f (σ a) (σ b) (σ c) (x (e i)) = 0 := by
    rw [← he]
    simpa [f] using congrArg σ (hx.roots i)
  apply coefficients_unique (hh 0) (hh 1) (hh 2) (hx.roots _) (hx.roots _) (hx.roots _)
    <;> exact hx.inj.ne (e.injective.ne (by decide))

theorem PairAction.disjoint [IsAlgClosed Ω] [CharZero Ω]
    (h : PairAction k x p q) (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    K⟮p,q⟯ ⊓ L = ⊥ := by
  intro K L
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  apply eq_bot_iff.mpr
  intro z hz
  let v : L := ⟨z,hz.2⟩
  have hv : v ∈ (⊥ : IntermediateField K L) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro μ
    obtain ⟨g,rfl⟩ := ρ.surjective μ
    obtain ⟨σ,hp,hq,hs⟩ := h g
    have hc := fix_septic_coefficients hx σ g.val hs
    have hd := (map_delta_perm σ g.val hs).trans (delta_even x g.property)
    let τ : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fix_oriented σ hc hd)
    have he : τ.toAlgHom.comp L.val = L.val.comp (ρ g).toAlgHom := by
      apply adjoin_algHom_ext K
      rintro _ ⟨i,rfl⟩
      change σ (x i) = ((ρ g) (labelIn K x i) : Ω)
      rw [hρ]
      exact hs i
    have hz' : τ z = z := by
      apply tensor_eq_on_adjoin τ.toRingEquiv.toRingHom (RingHom.id Ω)
        (F := K) (fun a => τ.commutes a) _ (⟨z,hz.1⟩ : K⟮p,q⟯)
      intro a ha
      rcases Set.mem_insert_iff.mp ha with ha|ha
      · rw [ha]; exact hp
      · rw [Set.mem_singleton_iff.mp ha]; exact hq
    exact Subtype.ext ((DFunLike.congr_fun he v).symm.trans hz')
  obtain ⟨w,hw⟩ := mem_bot.mp hv
  exact mem_bot.mpr ⟨w,congrArg Subtype.val hw⟩

end Septic
