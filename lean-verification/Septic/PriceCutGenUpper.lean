import Septic.PriceCutGenPoint
import Septic.PriceCutGenLabels
import Septic.PriceCosetDescent
import Septic.PriceScalarCompare

/-! Записка 58. §3. Общая оценка [G:H]s по кривой с линейным действием. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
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

theorem model [Infinite k] [CharZero M] [IsAlgClosed M] [Finite G]
    (j : P →ₐ[k] M) (hu : Function.Injective ρ) (hc : Over R c) (h : Curve k R S s) :
    ∃ (E L : IntermediateField k M) (π : (M ≃ₐ[E] M) → G),
      base ρ j ≤ E ∧ 0 < extensionDegree (base ρ j) E ∧
      extensionDegree (base ρ j) E ≤ s ∧ Algebra.trdeg k L ≤ 1 ∧
      (∀ σ a, σ (j a) = j (ρ (π σ) a)) ∧ Distinguishes (modelOver L π).val := by
  let F := base ρ j
  obtain ⟨p,hp⟩ := ambient_permutation (j:=j) hu le_rfl
  obtain ⟨x,u,hx,hn,hf,hd,hs,ht⟩ := point hu hc h hp
  obtain ⟨L,y,hl,hy,hh⟩ := h.atlas.field hx
  let E := enlarge F u
  let i := Scalar.includeAut (le_enlarge F u)
  let π := p ∘ i
  have he (σ : M ≃ₐ[E] M) : i σ u = u :=
    σ.commutes (⟨u,mem_enlarge F u⟩ : E)
  have ht' (σ : M ≃ₐ[E] M) : Ray x (twist R π σ x) := ht (i σ) (he σ)
  exact ⟨E,L,π,le_enlarge F u,hd,hs,hl,fun σ => hp (i σ),labels hc hy hh hn hf ht'⟩

theorem upper [CharZero k] [CharZero M] [IsAlgClosed M] [Finite G]
    {H : Type} [Group H] [Finite H] {ι : H →* G} {T : Rep n M H}
    {d : H → Fin n → Fin n → k}
    (j : P →ₐ[k] M) (hu : Function.Injective ρ) (hi : Function.Injective ι)
    (hc : Over T d) (h : Curve k T S s) : price ρ j 1 ≤ ι.range.index * s := by
  obtain ⟨E,L,p,he,hp,hd,hl,he',hm⟩ :=
    model (ρ:=ρ.comp ι) j (hu.comp hi) hc h
  exact induce_price hu hi he hp hd he' hm (by rw [Nat.cast_one];exact hl)

end CutGen

end Septic.Price
