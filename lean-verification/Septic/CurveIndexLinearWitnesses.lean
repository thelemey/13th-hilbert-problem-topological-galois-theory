import Septic.CurveIndexLinearSupport
import Septic.CurveIndexLinearRelations
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Tower

/-! Записка 04. §7, лемма 4. Спуск конечной системы соотношений, ограничивающей размерность. -/
namespace Septic.CurveIndex
open MvPolynomial
open scoped Classical
variable {C₀ I J : Type} [Field C₀] {P : Ideal (MvPolynomial I C₀)} {r : ℕ}

theorem defining_bounds [Finite I] (h : BoundedCoordinates r P) :
    ∃ T : Set C₀, T.Finite ∧
      ∀ (F M : Type) [Field F] [Field M] [Algebra F C₀] [Algebra C₀ M] [Algebra F M]
        [IsScalarTower F C₀ M], T ⊆ Set.range (algebraMap F C₀) →
        BoundedCoordinates r (vanishingIdeal F (zeroLocus M P)) := by
  choose p hp he using h
  obtain ⟨T,ht,hT⟩ := finite_family_coefficients p
  refine ⟨T,ht,?_⟩
  intro F M _ _ _ _ _ _ hm t
  obtain ⟨f,hf⟩ := hT t F hm
  refine ⟨f,fun hz => hp t (hf.symm.trans (by rw [hz,map_zero])),?_⟩
  intro x hx
  have hh := (mem_zeroLocus_iff.mp hx) _ (he t)
  rw [aeval_rename,← hf,aeval_map_algebraMap] at hh
  rwa [aeval_rename]

end Septic.CurveIndex
