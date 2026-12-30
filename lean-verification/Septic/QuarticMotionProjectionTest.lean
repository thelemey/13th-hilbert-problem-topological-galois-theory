import Septic.QuarticMotionEvenProjection
import Septic.QuarticMotionProjectedOrbit
import Septic.MotionsSelectRatios

/-! Записка 62. §6. Доминантность проекции, совместимой с одной транспозицией. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}
variable {k : Type} [Field k] [Algebra k M] {D E : Derivation k M M}
variable {π : (Label → M) →ₗ[M] (Label → M)} {y : Label → M}

open Motions Cardinal
variable [CharZero M]

theorem projection_test (hy : y 1 ≠ y 0) (hg : Realizes k y)
    (ht : 2 ≤ affRank k y 0 1)
    (hp : π 1 = 0) (hr : Module.finrank M (LinearMap.range π) = 3)
    (hd : ∀ (D : Derivation k M M) z, π (D ∘ z) = D ∘ π z)
    (ha : ∀ (φ : M ≃ₐ[k] M) z, π (φ ∘ z) = φ ∘ π z)
    {i j : Label} (hij : i ≠ j) (hs : ∀ z, π (z ∘ swap i j) = π z ∘ swap i j) :
    Big k (π y) := by
  have ht' : #(Fin 2) ≤ Algebra.trdeg k
      (IntermediateField.adjoin k (Set.range (normed y 0 1))) := by
    rw [mk_fin,← cast_rank,Nat.cast_le]
    exact ht
  obtain ⟨s,h⟩ := select_coordinates ht'
  have h₀ : normed y 0 1 0 = 0 := by simp [normed]
  have h₁ : normed y 0 1 1 = 1 := div_self (sub_ne_zero.mpr hy)
  obtain ⟨g,hh⟩ := projected_orbit hp hr hd h₀ h₁ h
  exact swap_projection hg ha hij hs (unnormalize hp hy hh)

end Septic.QuarticMotion
