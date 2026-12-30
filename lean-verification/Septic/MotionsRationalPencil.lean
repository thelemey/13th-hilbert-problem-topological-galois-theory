import Septic.MotionsRationalValue

/-! Записка 61. §4. Степень уравнения общего слоя P − tQ и сопряжённость всех его точек. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem pencil_max (ht : Transcendental M t) (P Q : M[X]) :
    (P.map (algebraMap M Ω) - C t * Q.map (algebraMap M Ω)).natDegree =
      max P.natDegree Q.natDegree := by
  let d := max P.natDegree Q.natDegree
  apply le_antisymm
  · apply (natDegree_sub_le _ _).trans
    rw [natDegree_map]
    exact max_le_max le_rfl (natDegree_mul_le.trans (by rw [natDegree_C,zero_add,natDegree_map]))
  by_cases hd : d = 0
  · exact hd.le.trans (Nat.zero_le _)
  apply le_natDegree_of_ne_zero
  rw [coeff_sub,coeff_map,coeff_C_mul,coeff_map]
  intro he
  have hh : C (P.coeff d) - X * C (Q.coeff d) = 0 :=
    (transcendental_iff_injective.mp ht) (by rw [map_sub,map_mul,aeval_C,aeval_C,aeval_X,map_zero];exact he)
  have hp : P.coeff d = 0 := by
    simpa using congrArg (fun r : M[X] => r.coeff 0) hh
  have hq : Q.coeff d = 0 := by
    simpa using congrArg (fun r : M[X] => r.coeff 1) hh
  rcases max_choice P.natDegree Q.natDegree with h|h
  · change d = P.natDegree at h
    rw [h] at hp
    exact hd (h.trans (by rw [leadingCoeff_eq_zero.mp hp,natDegree_zero]))
  change d = Q.natDegree at h
  rw [h] at hq
  exact hd (h.trans (by rw [leadingCoeff_eq_zero.mp hq,natDegree_zero]))

theorem Distinct.conjugate [IsAlgClosed Ω] (hs : Distinct P Q) (hz : Transcendental M z)
    (hu : aeval u P / aeval u Q = aeval z P / aeval z Q) :
    ∃ σ : Ω ≃ₐ[M⟮aeval z P / aeval z Q⟯] Ω, σ z = u := by
  have ht := hs.transcendental hz
  rw [← hu] at ht
  obtain ⟨σ,rfl⟩ := Descent.move_transcendental hz (trans_of_ratio ht)
  have hh : σ (aeval z P / aeval z Q) = aeval z P / aeval z Q := by
    rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,hu]
  have he : ∀ a ∈ M⟮aeval z P / aeval z Q⟯, σ a = a := by
    intro a ha
    induction ha using adjoin_induction with
    | mem a ha => exact (Set.mem_singleton_iff.mp ha).symm ▸ hh
    | algebraMap a => exact σ.commutes a
    | add _ _ _ _ ha hb => rw [map_add,ha,hb]
    | inv _ _ ha => rw [map_inv₀,ha]
    | mul _ _ _ _ ha hb => rw [map_mul,ha,hb]
  exact ⟨AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) (fun a => he _ a.property),rfl⟩

end Septic.Motions
