import Septic.CurveIndexLinearSupport
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Tower

/-! Записка 04. §7, лемма 4. Спуск условий принадлежности цели и инвариантность множества точек. -/
namespace Septic.CurveIndex
open MvPolynomial
open scoped Classical
variable {C₀ I J : Type} [Field C₀] {P : Ideal (MvPolynomial I C₀)} {r : ℕ}

theorem defining_equations [Finite I] (P : Ideal (MvPolynomial I C₀)) :
    ∃ T : Set C₀, T.Finite ∧
      ∀ (F M : Type) [Field F] [Field M] [Algebra F C₀] [Algebra C₀ M] [Algebra F M]
        [IsScalarTower F C₀ M], T ⊆ Set.range (algebraMap F C₀) →
        ∀ (e : M ≃ₐ[F] M) (x : I → M), x ∈ zeroLocus M P → e ∘ x ∈ zeroLocus M P := by
  obtain ⟨s,hs⟩ := (IsNoetherian.noetherian P)
  have he : Ideal.span (s : Set (MvPolynomial I C₀)) = P := hs
  obtain ⟨T,ht,hT⟩ := finite_family_coefficients (Subtype.val : s → MvPolynomial I C₀)
  refine ⟨T,ht,?_⟩
  intro F M _ _ _ _ _ _ hm e x hx
  rw [← he,zeroLocus_span] at hx ⊢
  intro p hp
  obtain ⟨f,hf⟩ := hT ⟨p,hp⟩ F hm
  have hh := hx p hp
  change MvPolynomial.map (algebraMap F C₀) f = p at hf
  rw [← hf,aeval_map_algebraMap] at hh ⊢
  exact (comp_aeval_apply x e.toAlgHom f).symm.trans (by rw [hh,map_zero])

end Septic.CurveIndex
