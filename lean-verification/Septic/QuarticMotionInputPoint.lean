import Septic.QuarticMotionPointQuartic
import Septic.QuarticMotionFinitePoint

/-! Записка 62. §8. Уравнения размеченного входа внутри алгебры координат. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}
open Finset Polynomial
variable {X : Label → M} {p : Fin 3 → M} {t : Label → K} {b' : Fin 3 → K}

def coordinateSet (X : Label → M) (p : Fin 3 → M) := Set.range X ∪ Set.range p

noncomputable abbrev CoordinateRing (K : Type) [Field K] [Algebra K M] (X : Label → M)
    (p : Fin 3 → M) := Algebra.adjoin K (coordinateSet X p)

def rootEntry (K : Type) [Field K] [Algebra K M] (X : Label → M) (p : Fin 3 → M)
    (i : Label) : CoordinateRing K X p :=
  ⟨X i,Algebra.subset_adjoin (Or.inl (Set.mem_range_self i))⟩

def coeffEntry (K : Type) [Field K] [Algebra K M] (X : Label → M) (p : Fin 3 → M)
    (i : Fin 3) : CoordinateRing K X p :=
  ⟨p i,Algebra.subset_adjoin (Or.inr (Set.mem_range_self i))⟩

theorem entry_product (K : Type) [Field K] [Algebra K M] (p : Fin 3 → M)
    (hp : ∏ i, X i = -1) : ∏ i, rootEntry K X p i = -1 := by
  apply (show Function.Injective (CoordinateRing K X p).val from Subtype.val_injective)
  rw [map_prod,map_neg,map_one]
  exact hp

theorem entry_moment (K : Type) [Field K] [Algebra K M] (p : Fin 3 → M)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, rootEntry K X p i ^ j = 0 := by
  intro j hj hj'
  apply (show Function.Injective (CoordinateRing K X p).val from Subtype.val_injective)
  simp only [map_sum,map_pow,map_zero]
  exact hs j hj hj'

theorem entry_zero {D : CoordinateRing K X p →ₗ[K] K}
    (hx : ∀ i, D (rootEntry K X p i) = 0)
    (hp : ∀ i, D (coeffEntry K X p i) = 0)
    (y : CoordinateRing K X p) (hy : (y : M) ∈ coordinateSet X p) : D y = 0 := by
  rcases hy with ⟨i,hi⟩|⟨i,hi⟩
  · rw [show y = rootEntry K X p i from Subtype.ext hi.symm,hx]
  rw [show y = coeffEntry K X p i from Subtype.ext hi.symm,hp]

end Septic.QuarticMotion
