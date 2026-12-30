import Septic.DifferentialBasis
import Septic.TwoParameters
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 61. §3. Пространство направлений и его координаты по произвольному трансцендентному набору. -/
namespace Septic.Motions
open IntermediateField Module Cardinal
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {ι : Type} {y : ι → M}
    {m r : ℕ} {a : Fin m → M}

noncomputable def velocities (k : Type) [Field k] [Algebra k M] (y : ι → M) :
    Derivation k M M →ₗ[M] (ι → M) where
  toFun D i := D (y i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem velocities_surj [CharZero M] (h : AlgebraicIndependent k a) :
    Function.Surjective (velocities k a) := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h
  intro u
  refine ⟨∑ j, u j • d j,?_⟩
  ext i
  rw [map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,show ∀ j, velocities k a (d j) i = if i = j then 1 else 0 from hd i]
  simp

theorem velocities_inj [CharZero M] (h : IsTranscendenceBasis k a) :
    Function.Injective (velocities k a) := by
  apply (injective_iff_map_eq_zero _).mpr
  exact fun D hD => derivation_zero_of_basis h D (fun i => congrFun hD i)

theorem direction_dimension [CharZero M] (h : IsTranscendenceBasis k a) :
    FiniteDimensional M (Derivation k M M) ∧ finrank M (Derivation k M M) = m := by
  let e := LinearEquiv.ofBijective (velocities k a) ⟨velocities_inj h,velocities_surj h.1⟩
  exact ⟨FiniteDimensional.of_injective _ e.injective,by rw [e.finrank_eq,finrank_pi,Fintype.card_fin]⟩

end Septic.Motions
