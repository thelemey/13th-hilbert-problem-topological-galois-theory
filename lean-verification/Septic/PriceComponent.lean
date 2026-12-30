import Septic.PriceOrbit

/-! Записка 58. §2. Получение поля кривой из спуска полной алгебры. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
variable {k Ω P M : Type} [Field k] [Field Ω] [Field P] [Field M]
    [Algebra k Ω] {E : IntermediateField k Ω}
variable {C : Type} [Field C] [Algebra C P] [Algebra C E] [Algebra C M]
    [Algebra k M] [Algebra E M] [IsScalarTower k E M] [IsScalarTower C E M]

theorem projected [FiniteDimensional C P] [CharZero C] [IsAlgClosed k]
    [Finite (M ≃ₐ[E] M)] [Nontrivial (M ≃ₐ[E] M)] (h : HasModel C P E 1)
    (j : P →ₐ[C] M) (hg : adjoin E (Set.range j) = ⊤) :
    ∃ U : IntermediateField k M, Component E U := by
  obtain ⟨D,ht,R,_,_,_,⟨e⟩⟩ := h
  obtain ⟨z,hz⟩ := Field.exists_primitive_element C P
  let f := (tensorEval E j).comp e.toAlgHom
  obtain ⟨S,hs,ha,hm⟩ := tensor_values (fun _ : Unit => f) (e.symm (1 ⊗ₜ[C] z))
  obtain ⟨U,hf,hr,hu,hv⟩ := small_orbit hs ha
  have he := hm ()
  simp only [f,AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.apply_symm_apply,
    tensorEval_tmul,map_one,one_mul] at he
  refine ⟨U,component hf (hr.trans (by simpa using ht)) hv ?_⟩
  have hn : j z ∈ adjoin E (U : Set M) := adjoin.mono E S _ hu he
  apply top_le_iff.mp
  rw [← hg,adjoin_le_iff]
  rintro _ ⟨a,rfl⟩
  have ha' : a ∈ C⟮z⟯ := by rw [hz];trivial
  induction ha' using adjoin_induction with
  | mem b hb => rw [Set.mem_singleton_iff.mp hb];exact hn
  | algebraMap b =>
    rw [j.commutes,IsScalarTower.algebraMap_apply C E M]
    exact (adjoin E _).algebraMap_mem _
  | add b c _ _ hb hc => rw [map_add];exact add_mem hb hc
  | mul b c _ _ hb hc => rw [map_mul];exact mul_mem hb hc
  | inv b _ hb => rw [map_inv₀];exact inv_mem hb

end Septic.Price
