import Septic.PlacesOrbitSet

/-! Записка 61. §6. Малое устойчивое поле для произвольного конечного действия и заданных функций. -/
namespace Septic.Motions
open IntermediateField Cardinal Places HasseWitt Torus
open scoped Classical IntermediateField
variable {k E G : Type} [Field k] [Field E] [Group G] [Algebra k E]
    {ρ : G →* (E ≃ₐ[k] E)} {T : Set E} {ι : Type} {v : ι → E} {f g : E}

theorem stable_model [Finite G] (ρ : G →* (E ≃ₐ[k] E))
    (he : (⊤ : IntermediateField k E).FG) (ht : T.Finite) :
    ∃ S : Set E, S.Finite ∧ T ⊆ S ∧ adjoin k S = ⊤ ∧
      ∀ σ, ∀ x ∈ S, ρ σ x ∈ S := by
  obtain ⟨s,hs,hh⟩ := fg_def.mp he
  let S := ⋃ σ : G, ρ σ '' (s ∪ T)
  have hl : s ∪ T ⊆ S := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨1,x,hx,by rw [map_one];rfl⟩
  refine ⟨S,Set.finite_iUnion (fun σ => (hs.union ht).image _),Set.subset_union_right.trans hl,
    top_le_iff.mp (hh ▸ adjoin.mono k s S (Set.subset_union_left.trans hl)),?_⟩
  intro σ x hx
  obtain ⟨τ,a,ha,rfl⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨σ*τ,a,ha,by rw [map_mul];rfl⟩

end Septic.Motions
