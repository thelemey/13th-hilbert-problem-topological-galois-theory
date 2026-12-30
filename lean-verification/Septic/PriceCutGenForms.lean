import Septic.PriceCutGenMatrices
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Записка 58. §3. Линейные формы на скрутке проективного пространства. -/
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

noncomputable def twist (R : Rep n M G) (π : (M ≃ₐ[E] M) → G)
    (σ : M ≃ₐ[E] M) (x : Vec n M) := R (π σ) (σ ∘ x)

noncomputable def forms (R : Rep n M G) (π : (M ≃ₐ[E] M) → G) : Submodule k (Vec n M) where
  carrier := {a | ∀ (σ : M ≃ₐ[E] M) x, σ (dotProduct a x) = dotProduct a (twist R π σ x)}
  zero_mem' := fun σ _ => by rw [zero_dotProduct,zero_dotProduct,map_zero]
  add_mem' := fun {a b} ha hb σ x => by rw [add_dotProduct,map_add,ha σ x,hb σ x,add_dotProduct]
  smul_mem' := fun t a ha σ x => by
    rw [smul_dotProduct,smul_dotProduct,Algebra.smul_def,Algebra.smul_def,map_mul,
      show σ (algebraMap k M t) = _ from (σ.restrictScalars k).commutes t,ha σ x]

theorem forms_apply (ha : a ∈ forms R π) (σ : M ≃ₐ[E] M) (x : Vec n M) :
    σ (dotProduct a x) = dotProduct a (twist R π σ x) := ha σ x

section
variable [Fintype G]

noncomputable def average (j : P →ₐ[k] M) (ρ : G →* (P ≃ₐ[k] P))
    (c : G → Fin n → Fin n → k) (i : Fin n) (p : P) : Vec n M :=
  ∑ g, j (ρ g p) • (algebraMap k M ∘ c g⁻¹ i)

theorem average_apply (hc : Over R c) (j : P →ₐ[k] M) (ρ : G →* (P ≃ₐ[k] P))
    (i : Fin n) (p : P) (x : Vec n M) :
    dotProduct (average j ρ c i p) x = ∑ g, j (ρ g p) * R g⁻¹ x i := by
  rw [average,sum_dotProduct]
  exact sum_congr rfl fun g _ => by rw [smul_dotProduct,hc];rfl

theorem average_mem (hc : Over R c)
    (hp : ∀ (σ : M ≃ₐ[E] M) p, σ (j p) = j (ρ (π σ) p)) (i : Fin n) (p : P) :
    average j ρ c i p ∈ forms R π := by
  intro σ x
  rw [average_apply hc,average_apply hc,map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (π σ)) _ _ (fun g => ?_)
  have he : σ (R g⁻¹ x i) = R g⁻¹ (σ ∘ x) i :=
    congrFun (hc.commutes g⁻¹ (σ.restrictScalars k) x) i
  rw [map_mul,hp,he,Equiv.coe_mulLeft,map_mul,AlgEquiv.mul_apply,
    twist,mul_inv_rev,← Module.End.mul_apply,← map_mul,inv_mul_cancel_right]

end

end CutGen

end Septic.Price
