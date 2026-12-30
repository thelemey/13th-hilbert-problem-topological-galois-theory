import Septic.CurveIndexOrbitTower
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Записка 04. §4. Алгебра независимых коэффициентов в критерии для упорядоченных корней. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k R K ι J : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing K] [Algebra k K] {ψ : R →ₐ[k] K} {a : J → R}

theorem separates_coefficients (hi : AlgebraicIndependent k (ψ ∘ a)) :
    Separates ψ.toRingHom (Algebra.adjoin k (Set.range a)) := by
  intro u hu he
  rw [Algebra.adjoin_range_eq_range_aeval] at hu
  obtain ⟨p,rfl⟩ := hu
  change ψ (MvPolynomial.aeval a p) = 0 at he
  rw [MvPolynomial.comp_aeval_apply] at he
  have hh : p = 0 := (algebraicIndependent_iff_injective_aeval.mp hi)
    (he.trans (map_zero _).symm)
  rw [hh,map_zero]

theorem fixes_coefficients (g : K →ₐ[k] K) (hg : ∀ i, g (ψ (a i)) = ψ (a i)) :
    FixesImage ψ.toRingHom (Algebra.adjoin k (Set.range a)) g.toRingHom := by
  intro u hu
  rw [Algebra.adjoin_range_eq_range_aeval] at hu
  obtain ⟨p,rfl⟩ := hu
  change g (ψ (MvPolynomial.aeval a p)) = ψ (MvPolynomial.aeval a p)
  rw [MvPolynomial.comp_aeval_apply,MvPolynomial.comp_aeval_apply,
    show (fun i => g (ψ (a i))) = (fun i => ψ (a i)) from funext hg]

variable [Nontrivial R] [IsDomain K] [Fintype ι] [DecidableEq ι] {t : ι → R}

theorem ordered_embedding (hi : AlgebraicIndependent k (ψ ∘ a))
    (ht : Function.Injective (ψ ∘ t)) (hd : Descends (Algebra.adjoin k (Set.range a)) t univ)
    (hg : ∀ i j, ∃ g : K →ₐ[k] K, (∀ l, g (ψ (a l)) = ψ (a l)) ∧
      ∀ l, g (ψ (t l)) = ψ (t (Equiv.swap i j l)))
    (hs : Algebra.adjoin k (Set.range t) = ⊤) : Function.Injective ψ := by
  refine (separates_coefficients hi).injective ht hd ?_ hs
  intro i _ j _
  obtain ⟨g,ha,hg'⟩ := hg i j
  refine ⟨g.toRingHom,fixes_coefficients g ha,?_,?_⟩
  · exact (hg' i).trans (by rw [Equiv.swap_apply_left];rfl)
  intro l hl hk
  exact (hg' l).trans (by rw [Equiv.swap_apply_of_ne_of_ne hl hk];rfl)

end Septic.CurveIndex
