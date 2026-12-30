import Septic.PriceCutGenOrbit
import Septic.PriceCutGenRatio
import Septic.PriceCutGenSpan

/-! Записка 58. §3. Орбита свободной точки и поле определения на скрутке. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}
    {c : G → Fin n → Fin n → k} {L E : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable {S : Set (Vec n M)}
variable {P : Type} [Field P] [Algebra k P] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {π : (M ≃ₐ[E] M) → G}

theorem Curve.twist_cut (h : Curve k R S s) (ha : a ∈ forms R π)
    (hx : Cut S a x) (σ : M ≃ₐ[E] M) : Cut S a (twist R π σ x) := by
  refine ⟨h.stable _ _ (h.defined (σ.restrictScalars k) _ hx.1),twist_ne hx.2.1 σ,?_⟩
  rw [← forms_apply ha,hx.2.2,map_zero]

theorem twist_value (ha : a ∈ forms R π) (hb : b ∈ forms R π)
    (σ : M ≃ₐ[E] M) (x : Vec n M) :
    σ (value a b x) = value a b (twist R π σ x) := by
  rw [value,map_div₀,forms_apply ha,forms_apply hb,value]

theorem Ray.nonzero (h : Ray y z) (hh : dotProduct b z ≠ 0) : dotProduct b y ≠ 0 := by
  obtain ⟨r,_,rfl⟩ := h
  intro he
  apply hh
  rw [dotProduct_smul,he,smul_zero]

theorem point [Infinite k] [CharZero M] [IsAlgClosed M] [Finite G]
    (hu : Function.Injective ρ) (hc : Over R c) (h : Curve k R S s)
    (hp : ∀ (σ : M ≃ₐ[E] M) p, σ (j p) = j (ρ (π σ) p)) :
    ∃ (x : Vec n M) (u : M), x ∈ S ∧ x ≠ 0 ∧ Free R x ∧
      0 < extensionDegree E (enlarge E u) ∧ extensionDegree E (enlarge E u) ≤ s ∧
      ∀ σ : M ≃ₐ[E] M, σ u = u → Ray x (twist R π σ x) := by
  have hw := forms_span hu hc hp
  obtain ⟨l,hl,⟨⟨x,hx⟩,t,ht⟩,hf⟩ := free_cut hw hc h
  obtain ⟨b,hb,hb'⟩ := separator hu hc hp hx.2.1
  obtain ⟨a,ha,hs⟩ := project hw hb' t
  let u := value a b x
  have hh (σ : M ≃ₐ[E] M) : ∃ i, Ray (t i) (twist R π σ x) ∧
      σ u = value a b (t i) := by
    obtain ⟨i,hi⟩ := ht _ (h.twist_cut hl hx σ)
    exact ⟨i,hi,(twist_value ha hb σ x).trans (hi.value_eq a b).symm⟩
  obtain ⟨hd,he⟩ := degree_bound (E:=E) (u:=u) (fun i => value a b (t i))
    (fun σ => (hh σ).imp fun _ h' => h'.2)
  refine ⟨x,u,hx.1,hx.2.1,hf x hx,hd,he,?_⟩
  intro σ hσ
  obtain ⟨i,hi,hu'⟩ := hh σ
  have hn : dotProduct b (twist R π σ x) ≠ 0 := by
    rw [← forms_apply hb]
    exact (map_ne_zero_iff σ σ.injective).mpr hb'
  exact (hs i (hi.nonzero hn) (hσ.symm.trans hu')).trans hi

end CutGen

end Septic.Price
