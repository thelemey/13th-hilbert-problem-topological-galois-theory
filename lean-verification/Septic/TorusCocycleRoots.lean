import Septic.TorusNormalLabels
import Septic.TorusCocycleFinite
import Septic.TorusOrientationMove

/-! Записка 57. §5. Системы корней, отвечающие произвольным коциклам, с учётом нетранзитивных действий. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K : IntermediateField k Ω} {d : ℕ}

theorem ordered_realization [CharZero Ω] {L : IntermediateField K Ω}
    [FiniteDimensional K L] [IsGalois K L] (π : (L ≃ₐ[K] L) →* Equiv.Perm (Fin n)) :
    ∃ z : Fin n → L, Function.Injective z ∧ (∀ g i, g (z i) = z (π g i)) ∧
      unorderedField k (L.val ∘ z) ≤ K := by
  obtain ⟨z,hz,hπ⟩ := normal_labels π
  refine ⟨z,hz,hπ,adjoin_le_iff.mpr ?_⟩
  rintro _ ⟨d,rfl⟩
  rw [← show (pointsPolynomial univ z).map L.val.toRingHom =
    pointsPolynomial univ (L.val ∘ z) from points_map _ z,Polynomial.coeff_map]
  exact (point_fixed (K:=K) _).mpr (fun g =>
    points_invariant g.toRingEquiv.toRingHom (π g) (hπ g) d)

theorem action_trivial {L : IntermediateField K Ω}
    [FiniteDimensional K L] [IsGalois K L] {π : (L ≃ₐ[K] L) →* Equiv.Perm (Fin n)}
    {z : Fin n → L} (hz : Function.Injective z) (hπ : ∀ g i, g (z i) = z (π g i))
    (hf : ∀ i, (z i).val ∈ K) (g : L ≃ₐ[K] L) : π g = 1 := by
  apply Equiv.ext
  intro i
  exact hz ((hπ g i).symm.trans ((point_fixed (K:=K) (z i)).mp (hf i) g))

theorem FiniteCharacter.obstruct [CharZero Ω] [IsAlgClosed Ω] {G : Type} [Group G]
    (h : FiniteCharacter K Ω G) (f : G →* Equiv.Perm (Fin n)) (hf : Function.Injective f)
    (hc : ClosedAt K d) {M : Type} [Field M] [Algebra k M] {y : Fin n → M}
    (hi : AlgebraicIndependent k y) :
    ¬ SplitsAt (unorderedField k y) y d := by
  rintro hs
  obtain ⟨L,hL,hN,π,g,hg⟩ := h
  obtain ⟨z,hz,hπ,he⟩ := ordered_realization (K:=K) (f.comp π)
  have ht := hs.specialize_closed hi hc (L.val.injective.comp hz) he
  exact hg (hf ((action_trivial hz hπ ht g).trans (map_one f).symm))

end Septic.Torus
