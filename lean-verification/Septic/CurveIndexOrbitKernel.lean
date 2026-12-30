import Septic.CurveIndexOrbitQuotient

/-! Записка 04. §4. Равенство идеала пяти коэффициентов ядру подстановки. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k M R S : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [CommRing S]
    {j : ℕ} {a b : R} {t : Fin 7 → R} {s : M}
variable [Algebra k R]

theorem ordered_kernel [IsDomain R] (hj : j = 1 ∨ j = 2)
    (ht : Function.Injective t) (he : orderedPoly t = sparse j a b)
    (hi : AlgebraicIndependent k (twoCoeffs a b))
    (hg : ∀ i l, ∃ g : R →ₐ[k] R, g a = a ∧ g b = b ∧
      ∀ u, g (t u) = t (Equiv.swap i l u)) :
    sparseIdeal k j = RingHom.ker (MvPolynomial.aeval t : RootVars k →ₐ[k] R) := by
  let ψ := Ideal.Quotient.liftₐ (sparseIdeal k j) (MvPolynomial.aeval t)
    (fun p hp => RingHom.mem_ker.mp (sparse_vanish he hp))
  haveI : Nontrivial (RootQuotient k j) := ⟨0,1,fun h => by
    have hh := congrArg ψ h
    rw [map_zero,map_one] at hh
    exact zero_ne_one hh⟩
  have hr : ψ ∘ universalLabels k j = t := by
    funext i
    exact MvPolynomial.aeval_X t i
  have hc (n : ℕ) : ψ (universalCoeffs k j n) = (sparse j a b).coeff n := by
    rw [← he]
    exact coeff_eval t n
  have hu : ψ ∘ universalPair k j = twoCoeffs a b := by
    funext i
    cases i with
    | inl u =>
      change ψ (universalCoeffs k j j) = a
      rw [hc,sparse_coeff]
      simp [show j ≠ 7 by omega,show j ≠ 0 by omega]
    | inr u =>
      change ψ (universalCoeffs k j 0) = b
      rw [hc,sparse_coeff]
      simp [show 0 ≠ j by omega]
  have hin : Function.Injective ψ := by
    refine ordered_embedding (ψ:=ψ) (a:=universalPair k j) (by rwa [hu])
      (t:=universalLabels k j) (by rwa [hr]) (universal_descends hj) ?_ (universal_generates k j)
    intro i l
    obtain ⟨g,ha,hb,hg'⟩ := hg i l
    refine ⟨g,?_,?_⟩
    · intro u
      rw [show ψ (universalPair k j u) = _ from congrFun hu u]
      cases u
      · exact ha
      exact hb
    intro u
    rw [show ψ (universalLabels k j u) = _ from congrFun hr u,
      show ψ (universalLabels k j (Equiv.swap i l u)) = _ from congrFun hr _]
    exact hg' u
  refine le_antisymm (sparse_vanish he) ?_
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hin
  rw [map_zero]
  exact RingHom.mem_ker.mp hp

end Septic.CurveIndex
