import Septic.ProjectorSpan
import Septic.PolynomialCriterion

/-! Записка 41, §11. Нулевое значение проектора на форме
образующего эквивалентно сжатию с возможной заменой образующего. -/
namespace Septic
open Polynomial

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero M] [Algebra.IsAlgebraic E M] (ht : Algebra.trdeg k E = 3)
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (u : Triple)

omit [CharZero M] in
theorem centerSeven_injective {y : Label → M} (hy : Function.Injective y) :
    Function.Injective (centerSeven y) := fun _ _ h => hy (sub_left_inj.mp h)

omit [Algebra.IsAlgebraic E M] in
theorem compression_of_orbit {y : Label → M} (hy : PermutesSeven ρ y)
    (hi : Function.Injective y) (hz : wedge k (y ∘ u) = 0) : HasCompression k ρ := by
  apply compression_of_dependent ρ.toMonoidHom hy hi (P := X)
    (by simp) (by simp) u
  simpa only [aeval_X] using (wedge_zero_iff_dependent k _).mp hz

variable [IsGalois E M] {x : Label → M} (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    {T : (Fin 3 → Label) → Module.End E (Forms k M 3)} (hT : Transports ρ u T)

include ht hρ hx hT in
theorem compression_iff_projector :
    HasCompression k ρ ↔ ∃ y : Label → M, PermutesSeven ρ y ∧ Function.Injective y ∧
      projector u T (wedge k (y ∘ u)) = 0 := by
  constructor
  · intro h
    obtain ⟨p,hp,hd,he⟩ := (compression_iff_polynomial ρ hρ hx u).mp h
    have hreal : Realizes E x := fun g => ⟨ρ g,hρ g⟩
    refine ⟨fun i => aeval (x i) p,?_,separates hreal hx hp hd,?_⟩
    · intro g i
      dsimp only
      rw [← hρ g i,aeval_algHom_apply]
    · rw [(wedge_zero_iff_dependent k _).mpr he,map_zero]
  · rintro ⟨y,hy,hi,he⟩
    rw [projector_apply ht ρ u hT hy] at he
    exact compression_of_orbit ρ u (PermutesSeven.center ρ hy) (centerSeven_injective hi) he

end Septic
