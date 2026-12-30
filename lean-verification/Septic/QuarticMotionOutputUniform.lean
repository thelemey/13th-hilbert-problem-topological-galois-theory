import Septic.QuarticMotionOutputParameter
import Septic.QuarticMotionFiniteUniform

/-! Записка 62. §8. Униформизатор h и точное поле вычетов над полем отношений. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}
open Finset Polynomial
variable {X : Label → M} {p : Fin 3 → M} {t : Label → K} {b' : Fin 3 → K}

variable [CharZero K]

theorem output_uniform (hbase : ∀ a : K, Reduces V (algebraMap K M a) (ρ a))
    (hx : ∀ i, Reduces V (X i) (ρ (t i))) (hb : ∀ i, Reduces V (p i) (ρ (b' i)))
    (hp : ∏ i, X i = -1) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0)
    (hc : (univ.image t).card = 4) {z : K}
    (he : quartic (b' 0) (b' 1) (b' 2) = factor t - C z)
    (hy : ∀ i, ∃ a : K, outputDifference X p i =
      algebraMap K M a * outputDifference X p 1)
    (hh : outputDifference X p 1 ≠ 0) (h₀ : Reduces V (outputDifference X p 1) 0) :
    Uniform ρ (outputDifference X p 1) (adjoin K (coordinateSet X p)) := by
  have hf : (coordinateSet X p).Finite := (Set.finite_range X).union (Set.finite_range p)
  have hr : ∀ x ∈ coordinateSet X p, ∃ t, Reduces V x (ρ t) := by
    rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,hx i⟩
    exact ⟨_,hb i⟩
  apply finite_uniform hf hbase hr hh h₀ (ringDifference K X p 1).property
  intro e hE D hd hD
  have ha : e ∘ rootEntry K X p = t := funext fun i =>
    ρ.injective ((hE (rootEntry K X p i)).unique (hx i))
  have hu : e ∘ coeffEntry K X p = b' := funext fun i =>
    ρ.injective ((hE (coeffEntry K X p i)).unique (hb i))
  exact difference_tangent hd hD hy hp hs ha hu hc he

end Septic.QuarticMotion
