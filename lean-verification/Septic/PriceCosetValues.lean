import Septic.PriceEquivariant

/-! Записка 58. §3. Индукция разделяющей алгебры продолжением функций нулём. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M G H : Type} [Field k] [Field M] [Algebra k M] [Group G] [Group H]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → H} {ι : H →* G} {u : H → M}

theorem extend_values (hi : Function.Injective ι) (hu : u ∈ modelOver L π) :
    ∃ v ∈ modelOver L (ι ∘ π), (∀ h, v (ι h) = u h) ∧ ∀ g ∉ ι.range, v g = 0 := by
  let v (g : G) := if hg : g ∈ ι.range then u (Classical.choose hg) else 0
  have he (h : H) : v (ι h) = u h := by
    have hh : ι h ∈ ι.range := ⟨h,rfl⟩
    rw [show v (ι h) = u (Classical.choose hh) by exact dif_pos hh]
    exact congrArg u (hi (Classical.choose_spec hh))
  have hz (g : G) (hg : g ∉ ι.range) : v g = 0 := dif_neg hg
  obtain ⟨hl,ha⟩ := mem_modelOver.mp hu
  refine ⟨v,⟨?_,?_⟩,he,hz⟩
  · intro g
    by_cases hg : g ∈ ι.range
    · obtain ⟨h,rfl⟩ := hg
      rw [he];exact hl h
    rw [hz g hg];exact L.zero_mem
  intro σ g
  change σ (v g) = v (ι (π σ)*g)
  by_cases hg : g ∈ ι.range
  · obtain ⟨h,rfl⟩ := hg
    rw [he,← map_mul,he,ha σ h]
  have hn : ι (π σ)*g ∉ ι.range := fun hh =>
    hg ((ι.range.mul_mem_cancel_left (show ι (π σ) ∈ ι.range from ⟨_,rfl⟩)).mp hh)
  rw [hz _ hn,hz _ hg,map_zero]

theorem induce_distinguishes (hi : Function.Injective ι)
    (hs : Distinguishes (modelOver L π).val) :
    Distinguishes (modelOver L (ι ∘ π)).val := by
  have he (g : G) (hg : g ≠ 1) : ∃ v ∈ modelOver L (ι ∘ π), v g ≠ v 1 := by
    by_cases h : g ∈ ι.range
    · obtain ⟨t,rfl⟩ := h
      obtain ⟨u,hu⟩ := hs t 1 (by rintro rfl;exact hg (map_one ι))
      obtain ⟨v,hv,hv',_⟩ := extend_values hi u.property
      exact ⟨v,hv,by rw [hv',← map_one ι,hv'];exact hu⟩
    obtain ⟨v,hv,hv',hz⟩ := extend_values hi (modelOver L π).one_mem
    exact ⟨v,hv,by rw [hz g h,← map_one ι,hv'];exact zero_ne_one⟩
  intro a b hab
  obtain ⟨v,hv,hne⟩ := he (a*b⁻¹) (mt mul_inv_eq_one.mp hab)
  refine ⟨⟨_,shift_values b⁻¹ hv⟩,?_⟩
  change v (a*b⁻¹) ≠ v (b*b⁻¹)
  rwa [mul_inv_cancel]

end Septic.Price
