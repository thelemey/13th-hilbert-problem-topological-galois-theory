import Septic.TorusRankMap
import Septic.TorusCyclicChar

/-! Записка 57. §4. Подгруппа пар из автоморфизма и набора его собственных значений на выделенных координатах. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {x : Fin n → Ω} {p : ℕ} (ξ : RootCharacter k p)

def scalePairs (σ : G →* (Ω ≃ₐ[k] Ω)) (x : Fin n → Ω) : Subgroup (G × Shifts p n) where
  carrier := {u | ∀ i, σ u.1 (x i) = algebraMap k Ω (ξ.val (u.2.toAdd i)) * x i}
  one_mem' := by
    intro i
    change σ 1 (x i) = algebraMap k Ω (ξ.val 0) * x i
    rw [map_one,ξ.zero,map_one,one_mul];rfl
  mul_mem' := by
    intro g h hg hh i
    change σ (g.1*h.1) (x i) = algebraMap k Ω (ξ.val (g.2.toAdd i + h.2.toAdd i)) * x i
    rw [map_mul,AlgEquiv.mul_apply,hh i,map_mul,(σ g.1).commutes,hg i,ξ.add,map_mul]
    ring
  inv_mem' := by
    intro g hg i
    change σ g.1⁻¹ (x i) = algebraMap k Ω (ξ.val (-g.2.toAdd i)) * x i
    apply (σ g.1).injective
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,map_mul,(σ g.1).commutes,
      hg i,← mul_assoc,← map_mul,← ξ.add,neg_add_cancel,ξ.zero,map_one,one_mul]
    rfl

def scaleProjection (hs : ∀ b : Columns p n, ∃ g : G,
    ∀ i, σ g (x i) = algebraMap k Ω (ξ.val (b i)) * x i) :
    RankMap p (scalePairs ξ σ x) n where
  p g := g.val.2.toAdd
  mul _ _ := rfl
  onto b := by
    obtain ⟨g,hg⟩ := hs b
    exact ⟨⟨(g,Multiplicative.ofAdd b),hg⟩,rfl⟩

end Septic.Torus
