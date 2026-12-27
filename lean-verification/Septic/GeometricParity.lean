import Septic.NoMarked
import Septic.CanonicalBounds

/-! Записка 46, теорема 1 для любого вложения с алгебраически
замкнутым полем значений той же степени трансцендентности. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}


def FiberParityBounds (k : Type) [Field k] [Algebra k M] (y : Label → M) : Prop :=
  let D := fiberBase k y
  (∃ (t : Label → M) (p q s : M), (∀ i, t i ∈ D) ∧ BranchFiber y t p q s) ∧
  ∀ (t : Label → M) (p q s : M), (∀ i, t i ∈ D) → BranchFiber y t p q s →
    (Transcendental D p ∨ Transcendental D q) ∧
    DisjointLayers D t p q ∧ EvenLayers D t p ∧ EvenLayers D t q ∧
    16 ≤ gapGenus D M ∧ (¬ HamiltonOver D t → 33 ≤ gapGenus D M)

variable [CharZero k] [CharZero M] [IsAlgClosed k]

theorem fiber_parity_bounds [IsAlgClosed (fiberBase k y)]
    (r : Realizes k y) (hi : Function.Injective y) (hc : CurveField (fiberBase k y) M)
    (ht : Algebra.trdeg k M = 3) (hr : crossRank k y = 3)
    (hz : crossRank k (fun i => y i^2) = 2) (hh : HasHamilton y) :
    FiberParityBounds k y := by
  obtain ⟨t,p,q,s,hu,h,_⟩ := fiber_functions r hi ht hr hz
  refine ⟨⟨t,p,q,s,hu,h⟩,?_⟩
  intro u a b c hm he
  have hd : Algebra.trdeg k (fiberBase k y) < crossRank k y := by
    rw [(fiber_base ht hz).1,hr]
    norm_num
  exact ⟨he.some_nonconstant hm hd,
    unmarked_genus r hi hc hd hh he hm (he.unmarked r hi hc hz hm hh)⟩

omit [CharZero M] in
theorem geometric_parity {Ω : Type} [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω]
    (j : M →ₐ[k] Ω) (r : Realizes k y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k M).FG) (ht : Algebra.trdeg k M = 3)
    (hu : Algebra.trdeg k Ω = 3) (hr : crossRank k y = 3)
    (hz : crossRank k (fun i => y i ^ 2) = 2) (hh : HasHamilton y) :
    FiberParityBounds k (fiberEmbedding j y ∘ y) := by
  let J := fiberEmbedding j y
  letI : IsAlgClosed (fiberBase k (J ∘ y)) := geometric_closed j y
  exact fiber_parity_bounds (geometric_realizes j r hi) (J.injective.comp hi)
    (geometric_curve j y hf ht hu hz) (geometric_dimension j y ht hu)
    ((crossRank_map J y).trans hr) ((square_rank_map J y).trans hz) (hh.embed J)

end Septic
