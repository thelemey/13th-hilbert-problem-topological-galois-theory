import Septic.TorusCohomology

/-! Записка 57. §5. Факторизация непрерывного коцикла через конечное расширение Галуа. -/
namespace Septic.Torus
open IntermediateField
open scoped Classical Topology
variable {K M G : Type} [Field K] [Field M] [Algebra K M] [Group G]

def FiniteCharacter (K M G : Type) [Field K] [Field M] [Algebra K M] [Group G] : Prop :=
  ∃ (L : IntermediateField K M), FiniteDimensional K L ∧ IsGalois K L ∧
    ∃ (f : (L ≃ₐ[K] L) →* G) (g : L ≃ₐ[K] L), f g ≠ 1

theorem Cocycles.factor [Normal K M] (f : Cocycles K M G) :
    ∃ (L : IntermediateField K M) (_ : FiniteDimensional K L) (_ : Normal K L)
      (g : (L ≃ₐ[K] L) →* G), ∀ σ, g (AlgEquiv.restrictNormalHom L σ) = f.val σ := by
  obtain ⟨L,hL,hN,h⟩ := (krullTopology_mem_nhds_one_iff_of_normal K M _).mp
    (f.property.mem_nhds f.val.ker.one_mem)
  let r := AlgEquiv.restrictNormalHom (F:=K) (K₁:=M) L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective M
  have he : r.ker ≤ f.val.ker := by
    rw [show r.ker = L.fixingSubgroup from L.restrictNormalHom_ker]
    exact h
  let g := r.liftOfSurjective hr (⟨f.val,he⟩ : {v : (M ≃ₐ[K] M) →* G // r.ker ≤ v.ker})
  refine ⟨L,hL,hN,g,fun σ => ?_⟩
  exact r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨f.val,he⟩ σ

theorem hOne_finite [Normal K M] [CharZero K] :
    Nontrivial (HOne K M G) ↔ FiniteCharacter K M G := by
  rw [hOne_nontrivial]
  constructor
  · rintro ⟨f,σ,hσ⟩
    obtain ⟨L,hL,hN,g,hg⟩ := f.factor
    letI : IsGalois K L := ⟨⟩
    exact ⟨L,hL,inferInstance,g,σ.restrictNormal L,fun h => hσ ((hg σ).symm.trans h)⟩
  rintro ⟨L,hL,hN,g,σ,hσ⟩
  let r := AlgEquiv.restrictNormalHom (F:=K) (K₁:=M) L
  obtain ⟨τ,hτ⟩ := (show Function.Surjective r from AlgEquiv.restrictNormalHom_surjective M) σ
  have he : r.ker ≤ (g.comp r).ker := fun a ha =>
    MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp ha,map_one])
  have ho : IsOpen ((g.comp r).ker : Set (M ≃ₐ[K] M)) := by
    apply Subgroup.isOpen_of_mem_nhds
    rw [show r.ker = L.fixingSubgroup from L.restrictNormalHom_ker] at he
    exact Filter.mem_of_superset (L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem) he
  exact ⟨⟨g.comp r,ho⟩,τ,by change g (r τ) ≠ 1;rw [hτ];exact hσ⟩

end Septic.Torus
