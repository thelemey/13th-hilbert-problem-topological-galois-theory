import Septic.TorusInertiaSigns
import Septic.TorusScalePairs

/-! Записка 57. §4. Подъём из диагонального действия порядка p в инерцию. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p : ℕ} (ξ : RootCharacter k p)

def PrimeDiagonal (K : IntermediateField k Ω) (y : Fin n → Ω) (s : Fin r → Fin n) : Prop :=
  ∀ b : Columns p r, ∃ g : Ω ≃ₐ[K] Ω, (∀ i, g (y i ^ p) = y i ^ p) ∧
    ∀ j, g (y (s j)) = algebraMap k Ω (ξ.val (b j)) * (y (s j))

variable [FiniteDimensional K Ω] [IsGalois K Ω] {s : Fin r → Fin n}

theorem prime_lift [Infinite k] [NeZero p] {V : ValuationSubring Ω} [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))
    (hn : ∀ i, y i ≠ 0) (hi : Function.Injective (powerValue V y))
    (hk : K ≤ generated k y) (hu : PrimeDiagonal ξ K y s) (b : Columns p r) :
    let I := inertia V (overBase K)
    ∃ g ∈ I, ∀ j, g (y (s j)) = algebraMap k Ω (ξ.val (b j)) * (y (s j)) := by
  intro I
  let L := extendScalars hk
  let H := L.fixingSubgroup
  obtain ⟨g,hs,hb⟩ := hu b
  have ht (i) : overBase K g (y i ^ p) = y i ^ p := hs i
  have hg (a : Ω) (hf : ∀ h ∈ H, overBase K h a = a) (hr : Reduces V a 0) :
      Reduces V (overBase K g a) 0 := by
    have hm : a ∈ L := by
      rw [← IsGalois.fixedField_fixingSubgroup L]
      exact (mem_fixedField_iff _ _).mpr hf
    rw [reduces_zero_iff,rational_value_pow (NeZero.ne p) (constants_unit hc) hn hi ht hm]
    exact reduces_zero_iff.mp hr
  obtain ⟨h,hh,hi'⟩ := lift_inertia hc H g hg
  have he (i) : (g*h) (y i) = g (y i) := by
    rw [AlgEquiv.mul_apply,(mem_fixingSubgroup_iff _ _).mp hh (y i) (inside k y i).property]
  exact ⟨g*h,hi',fun j => (he _).trans (hb j)⟩

end Septic.Torus
