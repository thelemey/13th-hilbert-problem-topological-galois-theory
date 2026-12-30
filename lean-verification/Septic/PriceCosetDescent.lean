import Septic.PriceCosetValues
import Septic.PriceProfile

/-! Записка 58. §3. Индукция от подгруппы сохраняет число параметров и регулярное действие. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M G H : Type} [Field k] [Field M] [Algebra k M] [Group G] [Group H]
    {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → H} {ι : H →* G} {u : H → M}
variable {P : Type} [Field P] [Algebra k P] {j : P →ₐ[k] M}
    {ρ : G →* (P ≃ₐ[k] P)} {d : ℕ}

theorem subgroup_base (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] M) (ι : H →* G) :
    base (ρ.comp ι) j = (fixedField (ι.range.map ρ)).map j := by
  have he : (ρ.comp ι).range = ι.range.map ρ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨ι y,⟨y,rfl⟩,rfl⟩
    rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨y,rfl⟩
  rw [base,he]

theorem subgroup_le (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] M) (ι : H →* G) :
    base ρ j ≤ base (ρ.comp ι) j := by
  rw [subgroup_base]
  exact IntermediateField.map_mono j (field_le ρ ι.range)

set_option maxHeartbeats 850000 in
theorem induce_model [CharZero M] [IsAlgClosed M] [Finite G] (hu : Function.Injective ρ)
    (hi : Function.Injective ι) (he : base ρ j ≤ E)
    (hπ : ∀ (σ : M ≃ₐ[E] M) a, σ (j a) = j (ρ (ι (π σ)) a))
    (hm : Distinguishes (modelOver L π).val) (ht : Algebra.trdeg k L ≤ d) :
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
  have ha (a : P) : Aligned (ι ∘ π) (f a) := by
    intro σ g
    change σ (j (ρ g a)) = j (ρ (ι (π σ)*g) a)
    rw [hπ,map_mul,AlgEquiv.mul_apply]
  have hs : Distinguishes f := by
    intro g t h
    by_contra! hh
    exact h (hu (AlgEquiv.ext fun a => j.injective (hh a)))
  letI := Fintype.ofFinite G
  let ψ : (L.comap E.val) →ₐ[k] L :=
    (E.val.comp (L.comap E.val).val).codRestrict L.toSubalgebra (fun a => a.property)
  exact ⟨f,fun _ _ => rfl,regular_model hs ha (action_size hu).2 (induce_distinguishes hi hm)
    ((trdeg_le_of_injective ψ ψ.injective).trans ht)⟩

theorem induce_price [CharZero M] [IsAlgClosed M] [Finite G] {b : ℕ}
    (hu : Function.Injective ρ) (hi : Function.Injective ι) (he : base (ρ.comp ι) j ≤ E)
    (hp : 0 < extensionDegree (base (ρ.comp ι) j) E)
    (hb : extensionDegree (base (ρ.comp ι) j) E ≤ b)
    (hπ : ∀ (σ : M ≃ₐ[E] M) a, σ (j a) = j (ρ (ι (π σ)) a))
    (hm : Distinguishes (modelOver L π).val) (ht : Algebra.trdeg k L ≤ d) :
    price ρ j d ≤ ι.range.index * b := by
  have hf := subgroup_le ρ j ι
  have hh : extensionDegree (base ρ j) (base (ρ.comp ι) j) = ι.range.index := by
    rw [subgroup_base]
    exact (fixed_cost hu j _).1
  have hg := degree_mul hf he
  have ht' : extensionDegree (base ρ j) E = ι.range.index *
      extensionDegree (base (ρ.comp ι) j) E := by rw [← hh];exact hg.symm
  have hc : extensionDegree (base ρ j) E ∈ costs ρ j d :=
    ⟨by rw [ht'];exact Nat.mul_pos (by rw [Subgroup.index_eq_card];exact Nat.card_pos) hp,
      E,hf.trans he,rfl,induce_model hu hi _ hπ hm ht⟩
  exact (Nat.sInf_le hc).trans (ht'.trans_le (Nat.mul_le_mul_left _ hb))

end Septic.Price
