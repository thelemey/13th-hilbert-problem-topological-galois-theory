import Septic.QuarticMotionInputPoint

/-! Записка 62. §8. Разности выходов и их дифференциалы в алгебре координат. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}
open Finset Polynomial
variable {X : Label → M} {p : Fin 3 → M} {t : Label → K} {b' : Fin 3 → K}

def outputDifference (X : Label → M) (p : Fin 3 → M) (i : Label) : M :=
  expression p (X i) - expression p (X 0)

noncomputable def ringDifference (K : Type) [Field K] [Algebra K M] (X : Label → M)
    (p : Fin 3 → M) (i : Label) : CoordinateRing K X p :=
  expression (coeffEntry K X p) (rootEntry K X p i) -
    expression (coeffEntry K X p) (rootEntry K X p 0)

theorem difference_value (K : Type) [Field K] [Algebra K M] (X : Label → M)
    (p : Fin 3 → M) (i : Label) :
    (ringDifference K X p i : M) = outputDifference X p i := rfl

theorem difference_zero {e : CoordinateRing K X p →ₐ[K] K} {D : CoordinateRing K X p →ₗ[K] K}
    (hd : AtPoint e D) (hh : D (ringDifference K X p 1) = 0)
    (hy : ∀ i, ∃ a : K, outputDifference X p i =
      algebraMap K M a * outputDifference X p 1) (i : Label) :
    D (ringDifference K X p i) = 0 := by
  obtain ⟨a,ha⟩ := hy i
  have he : ringDifference K X p i =
      algebraMap K (CoordinateRing K X p) a * ringDifference K X p 1 := Subtype.ext ha
  rw [he,hd,hd.constant,hh,mul_zero,mul_zero,add_zero]

theorem difference_tangent [CharZero K] {e : CoordinateRing K X p →ₐ[K] K}
    {D : CoordinateRing K X p →ₗ[K] K}
    (hd : AtPoint e D) (hh : D (ringDifference K X p 1) = 0)
    (hy : ∀ i, ∃ a : K, outputDifference X p i =
      algebraMap K M a * outputDifference X p 1)
    (hp : ∏ i, X i = -1) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0)
    (ht : e ∘ rootEntry K X p = t) (hb : e ∘ coeffEntry K X p = b')
    (hc : (univ.image t).card = 4) {z : K}
    (he : quartic (b' 0) (b' 1) (b' 2) = factor t - C z) :
    ∀ x : CoordinateRing K X p, (x : M) ∈ coordinateSet X p → D x = 0 := by
  subst t b'
  obtain ⟨ha,hb⟩ := hd.rigid (p:=coeffEntry K X p) (entry_product K p hp)
    (entry_moment K p hs) hc he (difference_zero hd hh hy)
  exact entry_zero ha hb

end Septic.QuarticMotion
