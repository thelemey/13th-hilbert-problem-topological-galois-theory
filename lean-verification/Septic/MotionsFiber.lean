import Septic.MotionsJoint

/-! Записка 61. §4. Сопряжённость всех корней уравнения P(X)=P(z) над общим значением. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem generic_value (hz : Transcendental M z) (hp : 0 < P.natDegree) :
    Transcendental M (aeval z P) :=
  hz.aeval P hp.ne' (mem_nonZeroDivisors_of_ne_zero
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)))

theorem conjugate [IsAlgClosed Ω] (hz : Transcendental M z) (hp : 0 < P.natDegree)
    (hu : aeval u P = aeval z P) :
    ∃ σ : Ω ≃ₐ[M⟮aeval z P⟯] Ω, σ z = u := by
  have ht := generic_value hz hp
  rw [← hu] at ht
  obtain ⟨σ,hσ⟩ := Descent.move_transcendental hz (transcendental_aeval_iff.mp ht).1
  have hh : σ (aeval z P) = aeval z P := by
    rw [← aeval_algHom_apply,hσ,hu]
  have hs : ∀ a ∈ M⟮aeval z P⟯, σ a = a := by
    intro a ha
    induction ha using adjoin_induction with
    | mem a ha => exact (Set.mem_singleton_iff.mp ha).symm ▸ hh
    | algebraMap a => exact σ.commutes a
    | add _ _ _ _ ha hb => rw [map_add,ha,hb]
    | inv _ _ ha => rw [map_inv₀,ha]
    | mul _ _ _ _ ha hb => rw [map_mul,ha,hb]
  exact ⟨AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) (fun a => hs _ a.property),hσ⟩

theorem fiber_simple [CharZero M] (hz : Transcendental M z) (hp : 0 < P.natDegree)
    (hu : aeval u P = aeval z P) : aeval u (derivative P) ≠ 0 := by
  have ht := generic_value hz hp
  rw [← hu] at ht
  intro he
  have hx := (transcendental_aeval_iff.mp ht).1
  have had : derivative P = 0 := (transcendental_iff_injective.mp hx)
    (he.trans (map_zero _).symm)
  exact hp.ne' (natDegree_eq_zero_of_derivative_eq_zero had)

end Septic.Motions
