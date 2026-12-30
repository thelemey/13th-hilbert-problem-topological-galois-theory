import Septic.TorusInertiaSigns

/-! Записка 57. §§2,4. Подъём подгруппы смен знаков в инерцию, когда само поле базы не порождено квадратами. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}

def Diagonal (K : IntermediateField k Ω) (y : Fin n → Ω) (p : Fin r → Fin n) : Prop :=
  ∀ b : Bits r, ∃ g : Ω ≃ₐ[K] Ω, (∀ i, g (y i ^ 2) = y i ^ 2) ∧
    ∀ j, g (y (p j)) = signed (b j) (y (p j))

variable [FiniteDimensional K Ω] [IsGalois K Ω] {p : Fin r → Fin n}

theorem diagonal_lift [Infinite k] {V : ValuationSubring Ω} [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))
    (hn : ∀ i, y i ≠ 0) (hi : Function.Injective (powerValue V y))
    (hk : K ≤ generated k y) (hu : Diagonal K y p) (b : Bits r) :
    let I := inertia V (overBase K)
    let S := (generated K (fun i => y i ^ 2)).fixingSubgroup
    ∃ g ∈ I ⊓ S, ∀ j, g (y (p j)) = signed (b j) (y (p j)) := by
  intro I S
  let L := extendScalars hk
  let H := L.fixingSubgroup
  obtain ⟨g,hs,hb⟩ := hu b
  have ht (i) : overBase K g (y i ^ 2) = y i ^ 2 := hs i
  have hg (a : Ω) (hf : ∀ h ∈ H, overBase K h a = a) (hr : Reduces V a 0) :
      Reduces V (overBase K g a) 0 := by
    have hm : a ∈ L := by
      rw [← IsGalois.fixedField_fixingSubgroup L]
      exact (mem_fixedField_iff _ _).mpr hf
    rw [reduces_zero_iff,rational_value (constants_unit hc) hn hi ht hm]
    exact reduces_zero_iff.mp hr
  obtain ⟨h,hh,hi'⟩ := lift_inertia hc H g hg
  have he (i) : (g*h) (y i) = g (y i) := by
    rw [AlgEquiv.mul_apply,(mem_fixingSubgroup_iff _ _).mp hh (y i) (inside k y i).property]
  refine ⟨g*h,⟨hi',?_⟩,fun j => (he _).trans (hb j)⟩
  apply (mem_fixingSubgroup_iff _ _).mpr
  intro a ha
  induction ha using adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    change (g*h) (y i ^ 2) = y i ^ 2
    rw [map_pow,he,← map_pow,hs]
  | algebraMap a => exact (g*h).commutes a
  | add z w _ _ hz hw => rw [map_add,hz,hw]
  | inv z _ hz => rw [map_inv₀,hz]
  | mul z w _ _ hz hw => rw [map_mul,hz,hw]

end Septic.Torus
