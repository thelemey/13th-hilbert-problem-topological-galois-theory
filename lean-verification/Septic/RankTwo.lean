import Septic.ScaleRank
import Septic.TraceMean

/-! Записка 41, лемма 2. Сжатие даёт бесследовую семёрку
ранга ровно два без перехода к большему полю. -/
namespace Septic
open Module

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero E] [CharZero M] [IsAlgClosed k] [IsGalois E M] [FiniteDimensional E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) {x : Label → M} (hρ : PermutesSeven ρ x)
    (hx : Function.Injective x) {b : Fin 3 → E} (hb : IsTranscendenceBasis k b)

omit [CharZero E] [CharZero M] [IsAlgClosed k] [IsGalois E M] [FiniteDimensional E M] in
theorem realizes_constants {y : Label → M} (hy : PermutesSeven ρ y) : Realizes k y :=
  fun g => ⟨(ρ g).restrictScalars k,hy g⟩

omit [CharZero E] [CharZero M] [IsAlgClosed k] [IsGalois E M] [FiniteDimensional E M] in
theorem basis_upstairs [Algebra.IsAlgebraic E M] (hb : IsTranscendenceBasis k b) :
    IsTranscendenceBasis k (algebraMap E M ∘ b) := by
  have hi : AlgebraicIndependent k (algebraMap E M ∘ b) :=
    ((IsScalarTower.toAlgHom k E M).algebraicIndependent_iff (algebraMap E M).injective).mpr hb.1
  apply hi.isTranscendenceBasis_of_trdeg_le_of_finite
  rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,hb.cardinalMk_eq_trdeg]

include hρ hx hb in
omit [FiniteDimensional E M] in
theorem rank_two (hc : HasCompression k ρ) (u : Triple) :
    ∃ y : Label → M, PermutesSeven ρ y ∧ Function.Injective y ∧
      ∑ i, y i = 0 ∧ diffRank k y = 2 := by
  have ht : Algebra.trdeg k E = 3 := by rw [← hb.cardinalMk_eq_trdeg]; simp
  obtain ⟨T,hT⟩ := transports_exist ht ρ u
  obtain ⟨v,hv,hi,hz⟩ := (compression_iff_projector ht ρ u hρ hx hT).mp hc
  rw [projector_apply ht ρ u hT hv] at hz
  let z := centerSeven v
  have hr : PermutesSeven ρ z := PermutesSeven.center ρ hv
  have hs : ∑ i, z i = 0 := centerSeven_sum v
  have hj : Function.Injective z := centerSeven_injective hi
  have he : Realizes k z := realizes_constants ρ hr
  have hh : diffRank k z < 3 := lt_of_not_ge fun h => (rank_three_iff he u).mp h hz
  have hp := diffRank_pos he hj
  by_cases h : diffRank k z = 2
  · exact ⟨z,hr,hj,hs,h⟩
  obtain ⟨i,hn,hd⟩ := increase_scale (basis_upstairs (M := M) hb) he hj (by omega)
  let t := algebraMap E M (b i)
  refine ⟨fun j => t * z j,?_,fun a b hab => hj (mul_left_cancel₀ hn hab),?_,hd⟩
  · intro g j
    dsimp only [t]
    rw [map_mul,AlgEquiv.commutes,hr g j]
  · rw [← Finset.mul_sum,hs,mul_zero]

end Septic
