import Septic.PriceCutGenForms
import Septic.PriceEquivariantValues

/-! Записка 58. §3. Построение согласованных функций из проективной точки. -/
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

def coordinate (R : Rep n M G) (x : Vec n M) (i j : Fin n) (g : G) :=
  R g⁻¹ x i / R g⁻¹ x j

theorem transformed (hc : Over R c) (σ : M ≃ₐ[E] M)
    (ht : Ray x (twist R π σ x)) (g : G) :
    Ray (R (π σ * g)⁻¹ x) (σ ∘ R g⁻¹ x) := by
  have hh := ht.linear (R (π σ * g)⁻¹)
  have he : σ ∘ R g⁻¹ x = R g⁻¹ (σ ∘ x) := hc.commutes g⁻¹ (σ.restrictScalars k) x
  rw [twist,← Module.End.mul_apply,← map_mul,mul_inv_rev,inv_mul_cancel_right,← he] at hh
  rw [mul_inv_rev]
  exact hh

theorem label_aligned (hc : Over R c)
    (ht : ∀ σ : M ≃ₐ[E] M, Ray x (twist R π σ x)) (i j : Fin n) :
    Aligned π (coordinate R x i j) := by
  intro σ g
  rw [coordinate,coordinate,map_div₀]
  exact ((transformed hc σ (ht σ) g).ratio i j).symm

theorem label_mem (hc : Over R c) (hy : Ray y x) (hl : ∀ i, y i ∈ L)
    (ht : ∀ σ : M ≃ₐ[E] M, Ray x (twist R π σ x)) (i j : Fin n) :
    coordinate R x i j ∈ modelOver L π := by
  refine ⟨fun g => ?_,label_aligned hc ht i j⟩
  rw [coordinate,← (hy.linear (R g⁻¹)).ratio]
  exact div_mem (hc.stable _ hl _) (hc.stable _ hl _)

theorem labels (hc : Over R c) (hy : Ray y x) (hl : ∀ i, y i ∈ L)
    (hx : x ≠ 0) (hf : Free R x)
    (ht : ∀ σ : M ≃ₐ[E] M, Ray x (twist R π σ x)) :
    Distinguishes (modelOver L π).val := by
  intro g b h
  by_contra! hh
  apply h
  apply inv_injective
  apply hf.separate
  apply of_ratios (acted_ne R _ hx) (acted_ne R _ hx)
  exact fun i j => hh ⟨_,label_mem hc hy hl ht i j⟩

end CutGen

end Septic.Price
