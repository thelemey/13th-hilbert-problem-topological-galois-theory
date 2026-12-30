import Septic.PriceRegularModel
import Septic.TorusRootAction
import Septic.PriceOrbit

/-! Записка 58. §4. Спуск полной алгебры по верной нумерации корней. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1200000
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G} {u w : G → M}
variable {C P : Type} [Field C] [Field P] [Algebra C P] [Algebra C E]
    [Algebra C M] [IsScalarTower C E M] {d : ℕ} {f : P →ₐ[C] (G → M)}
variable {n : ℕ} {y : Fin n → M} {α : G →* Equiv.Perm (Fin n)}

theorem distinguish_labels (hi : Function.Injective α) (hy : Function.Injective y)
    (hl : ∀ i, y i ∈ L)
    (he : ∀ (σ : M ≃ₐ[E] M) i, σ (y i) = y (α (π σ) i)) :
    Distinguishes (modelOver L π).val := by
  intro a b hab
  obtain ⟨i,hi'⟩ : ∃ i, α a i ≠ α b i := by
    by_contra! h
    exact hab (hi (Equiv.ext h))
  let v (g : G) := y (α g i)
  have hv : v ∈ modelOver L π := by
    refine ⟨fun _ => hl _,fun σ g => ?_⟩
    unfold v
    rw [he,map_mul,Equiv.Perm.mul_apply]
  exact ⟨⟨v,hv⟩,fun h => hi' (hy h)⟩

theorem label_field [CharZero M] (E : IntermediateField k M) (hy : Function.Injective y)
    (ht : Algebra.trdeg k (unorderedField k y) ≤ d) :
    ∃ L : IntermediateField k M, (∀ i, y i ∈ L) ∧ Algebra.trdeg k (L.comap E.val) ≤ d := by
  let B := unorderedField k y
  let T := generated B y
  let L := T.restrictScalars k
  obtain ⟨hf,_,_⟩ := ordered_field k hy
  let j : (L.comap E.val) →ₐ[k] L :=
    (E.val.comp (L.comap E.val).val).codRestrict L.toSubalgebra (fun a => a.property)
  refine ⟨L,fun i => (inside B y i).property,?_⟩
  apply (trdeg_le_of_injective j j.injective).trans
  change Algebra.trdeg k T ≤ _
  rw [trdeg_algebraic k B T]
  exact ht

theorem regular_labels [CharZero M] [IsAlgClosed M] [Finite G] [FiniteDimensional C P]
    (hf : Distinguishes f) (ha : ∀ a, Aligned π (f a)) (hp : finrank C P = Nat.card G)
    (hi : Function.Injective α) (hy : Function.Injective y)
    (he : ∀ (σ : M ≃ₐ[E] M) i, σ (y i) = y (α (π σ) i))
    (ht : Algebra.trdeg k (unorderedField k y) ≤ d) : RegularModel E f d := by
  letI := Fintype.ofFinite G
  obtain ⟨L,hl,hh⟩ := label_field E hy ht
  exact regular_model hf ha hp (distinguish_labels hi hy hl he) hh

end Septic.Price
