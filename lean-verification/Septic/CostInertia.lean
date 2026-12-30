import Septic.CostStabilizer
import Septic.TorusPrimeDiagonalCost
import Septic.TorusRealize

/-! Записка 60. §2. Продолжение действия с вложенного рационального поля в инерцию. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω P : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    {K E F : IntermediateField k Ω} {u : List ℕ}
    {n : ℕ} {x : Fin n → P} {j : P →ₐ[k] Ω} {τ : A →* (P ≃ₐ[k] P)}

theorem field_range (j : P →ₐ[k] Ω) (ht : generated k x = ⊤) :
    generated k (j ∘ x) = j.fieldRange := by
  rw [AlgHom.fieldRange_eq_map,← ht,generated,generated,adjoin_map,Set.range_comp]

theorem extend_action [IsGalois K Ω] (hk : K ≤ j.fieldRange)
    (s : P ≃ₐ[k] P) (hs : ∀ a, j a ∈ K → s a = a) :
    ∃ g : Ω ≃ₐ[K] Ω, ∀ b, g (j b) = j (s b) := by
  let L := j.fieldRange
  let f : P →ₐ[k] L := j.codRestrict L.toSubalgebra fun a => ⟨a,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨a,b,rfl⟩
    exact ⟨b,rfl⟩
  let e := AlgEquiv.ofBijective f ⟨f.injective,hf⟩
  let t := e.symm.trans (s.trans e)
  have he (a) : t (e a) = e (s a) := by simp [t]
  have ht (a : L) (ha : a.val ∈ K) : t a = a := by
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [he,hs b ha]
  obtain ⟨g,hg⟩ := lift_over hk t ht
  exact ⟨g,fun a => (hg (e a)).trans (congrArg Subtype.val (he a))⟩

variable [FiniteDimensional K Ω] [IsGalois K Ω] [Infinite k] {V : ValuationSubring Ω}
    [Algebra k (Resid V)]

theorem inertia_extend (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))
    (hk : K ≤ j.fieldRange) (ht : generated k x = ⊤)
    (hn : ∀ i, (j ∘ x) i ≠ 0) (hi : Function.Injective (powerValue V (j ∘ x)))
    (s : P ≃ₐ[k] P) (hs : ∀ a, j a ∈ K → s a = a)
    {q : ℕ} (hq : q ≠ 0) (hp : ∀ i, s (x i ^ q) = x i ^ q) :
    ∃ g ∈ inertia V (overBase K), ∀ b, g (j b) = j (s b) := by
  let L := extendScalars hk
  let H := L.fixingSubgroup
  obtain ⟨g,hg⟩ := extend_action hk s hs
  have hv (i) : overBase K g ((j ∘ x) i ^ q) = (j ∘ x) i ^ q := by
    change g (j (x i) ^ q) = j (x i) ^ q
    rw [← map_pow,hg,hp]
  have ha (a : Ω) (hf : ∀ h ∈ H, overBase K h a = a) (hr : Reduces V a 0) :
      Reduces V (overBase K g a) 0 := by
    have hm : a ∈ L := by
      rw [← IsGalois.fixedField_fixingSubgroup L]
      exact (mem_fixedField_iff _ _).mpr hf
    have hm' : a ∈ generated k (j ∘ x) := by rw [field_range j ht];exact hm
    rw [reduces_zero_iff,rational_value_pow hq (constants_unit hc) hn hi hv hm']
    exact reduces_zero_iff.mp hr
  obtain ⟨h,hh,hu⟩ := lift_inertia hc H g ha
  refine ⟨g*h,hu,fun b => ?_⟩
  have hb : j b ∈ L := (show j b ∈ j.fieldRange from ⟨b,rfl⟩)
  rw [AlgEquiv.mul_apply,(mem_fixingSubgroup_iff _ _).mp hh _ hb,hg]

end Septic.Cost
