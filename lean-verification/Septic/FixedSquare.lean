import Septic.OrbitGenerators
import Septic.RootSlots

/-! Записка 48, §6. Стабилизатор метки не меняет знак
квадратного корня, лежащего в поле разложения. Достаточно
порождаемости чётных перестановок шестёрки трёхциклами. -/
namespace Septic
open Equiv Equiv.Perm MulAction IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M] {i : Label}
    (π : A7 ≃* (M ≃ₐ[E] M))

theorem fixed_by_three_cycles {H : Subgroup A7}
    (h : ∀ g : A7, g • i = i → g^3 = 1 → g ∈ H)
    {g : A7} (hg : g • i = i) : g ∈ H := by
  let p := fun l : Label => l ≠ i
  letI : DecidablePred p := fun l => inferInstanceAs (Decidable (l ≠ i))
  let K := (H.map (alternatingGroup Label).subtype).comap (ofSubtype (p := p))
  have hl : alternatingGroup (Subtype p) ≤ K := by
    rw [← closure_three_cycles_eq_alternating]
    rw [Subgroup.closure_le]
    intro e he
    change IsThreeCycle e at he
    have hm : ofSubtype e ∈ alternatingGroup Label := by
      rw [mem_alternatingGroup,sign_ofSubtype]
      exact he.sign
    let f : A7 := ⟨_,hm⟩
    have hf : f • i = i := ofSubtype_apply_of_not_mem e (show ¬ p i from fun hx => hx rfl)
    have hf' : f^3 = 1 := by
      apply Subtype.ext
      change (alternatingGroup Label).subtype (f^3) = _
      rw [map_pow]
      change (ofSubtype e)^3 = 1
      rw [← map_pow,← he.orderOf,pow_orderOf_eq_one,map_one]
    exact ⟨f,h f hf hf',rfl⟩
  have hi : g.val i = i := hg
  have hp (l) : p (g.val l) ↔ p l := by
    unfold p
    exact not_congr ⟨fun e => g.val.injective (e.trans hi.symm),fun e => e ▸ hi⟩
  let u := g.val.subtypePerm hp
  have hu : ofSubtype u = g.val := ofSubtype_subtypePerm hp (by
    intro l hn he;subst l;exact hn hi)
  have hu' : u ∈ alternatingGroup (Subtype p) := by
    rw [mem_alternatingGroup,← sign_ofSubtype,hu]
    exact mem_alternatingGroup.mp g.property
  obtain ⟨a,ha,he⟩ := hl hu'
  exact (show a = g from Subtype.ext (he.trans hu)) ▸ ha

theorem fixed_square {v : M} (h : ∀ g : A7, g • i = i → π g (v^2) = v^2)
    (g : A7) (hg : g • i = i) : π g v = v := by
  let H := (stabilizer (M ≃ₐ[E] M) v).comap π.toMonoidHom
  suffices g ∈ H from mem_stabilizer_iff.mp (show π g ∈ stabilizer (M ≃ₐ[E] M) v from this)
  refine fixed_by_three_cycles (fun e he h3 => ?_) hg
  change π e v = v
  have hh := h e he
  rw [map_pow] at hh
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with ht|ht
  · exact ht
  · have hm : π (e^3) v = v := by rw [h3,map_one];rfl
    rw [show e^3=e*(e*e) by rw [pow_succ,pow_two,mul_assoc],map_mul,map_mul] at hm
    change π e (π e (π e v)) = v at hm
    rw [ht,map_neg,ht,neg_neg] at hm
    exact hm

theorem fixed_square_member [IsGalois E M] {x : Label → M}
    (hx : PermutesSeven π x) (hi : Function.Injective x) {v : M}
    (h : ∀ g : A7, g • i = i → π g (v^2) = v^2) : v ∈ E⟮x i⟯ := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  rw [← IsGalois.fixedField_fixingSubgroup E⟮x i⟯,fixing_simple,mem_fixedField_iff]
  intro σ
  obtain ⟨g,rfl⟩ := π.surjective σ
  intro hg
  exact fixed_square π h g (hi ((hx g i).symm.trans (mem_stabilizer_iff.mp hg)))

end Septic
