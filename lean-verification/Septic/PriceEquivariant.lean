import Septic.PriceModelLabels
import Septic.PriceAmbientRestriction

/-! Записка 58. §4. От эквивариантных меток к модели произвольного торсора после расширения. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct Nat
variable {k M P G : Type} [Field k] [Field M] [Field P]
    [Algebra k M] [Algebra k P] [Group G] [Finite G]
    {E : IntermediateField k M} {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M}
    {d n : ℕ} {α : G →* Equiv.Perm (Fin n)} {x : Fin n → P} {y : Fin n → M}

def Descended (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] M) (he : base ρ j ≤ E) (d : ℕ) : Prop :=
  let C := fixedField ρ.range
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C M := ((algebraMap E M).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ∃ f : P →ₐ[C] (G → M), (∀ a g, f a g = j (ρ g a)) ∧ RegularModel E f d

omit [Finite G] in
theorem Descended.forget {he : base ρ j ≤ E} (h : Descended ρ j he d) :
    FullDescent ρ j he d := by
  let C := fixedField ρ.range
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C M := ((algebraMap E M).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨f,_,hf⟩ := h
  exact RegularModel.forget (C:=C) (E:=E) (f:=f) hf

set_option maxHeartbeats 850000 in
theorem of_labels [CharZero M] [IsAlgClosed M] (hu : Function.Injective ρ)
    (he : base ρ j ≤ E) (hi : Function.Injective α) (hy : Function.Injective y)
    (ht : Algebra.trdeg k (unorderedField k y) ≤ d)
    (hx : ∀ g i, ρ g (x i) = x (α g i))
    (hσ : ∀ (σ : M ≃ₐ[E] M) (p : Equiv.Perm (Fin n)),
      (∀ i, σ (j (x i)) = j (x (p i))) → ∀ i, σ (y i) = y (p i)) :
    Descended ρ j he d := by
  let C := fixedField ρ.range
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C M := ((algebraMap E M).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional C P := (action_size hu).1
  let f : P →ₐ[C] (G → M) :=
    { toFun := fun a g => j (ρ g a)
      map_zero' := funext fun _ => by simp
      map_one' := funext fun _ => by simp
      map_add' := fun a b => funext fun g => by simp
      map_mul' := fun a b => funext fun g => by simp
      commutes' := fun a => funext fun g => congrArg j
        ((mem_fixedField_iff _ _).mp a.property (ρ g) ⟨g,rfl⟩) }
  obtain ⟨π,hπ⟩ := ambient_permutation hu he
  have ha (a : P) : Aligned π (f a) := by
    intro σ g
    change σ (j (ρ g a)) = j (ρ (π σ*g) a)
    rw [hπ,map_mul,AlgEquiv.mul_apply]
  have hs : Distinguishes f := by
    intro g t h
    by_contra! hh
    exact h (hu (AlgEquiv.ext fun a => j.injective (hh a)))
  have hh (σ : M ≃ₐ[E] M) (i) : σ (y i) = y (α (π σ) i) :=
    hσ σ (α (π σ)) (fun l => by rw [hπ,hx]) i
  exact ⟨f,fun _ _ => rfl,regular_labels hs ha (action_size hu).2 hi hy hh ht⟩

end Septic.Price
