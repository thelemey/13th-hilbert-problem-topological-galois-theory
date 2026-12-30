import Septic.SmallStage

/-! Записка 61. §7. Корень степени меньше семи даёт допустимый шаг, сохраняющий полную группу. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {i j : Label} {n : ℕ} {u : M}
variable {K E : IntermediateField k M} {L : IntermediateField K M}

theorem radical_step (hn : 0 < n) (hu : u^n ∈ E) :
    Step E (E⟮u⟯.restrictScalars k) := by
  let a : E := ⟨_,hu⟩
  let B := k⟮a⟯
  have ht := trdeg_generators k (fun _ : Unit => a)
  rw [Set.range_const,Cardinal.mk_fintype,Fintype.card_unit,Nat.cast_one] at ht
  apply step_iff_adjoin.mpr
  refine ⟨B,ht.trans_lt (by norm_num),u,IsAlgebraic.of_pow hn ?_,rfl⟩
  exact isAlgebraic_algebraMap (A:=M) (⟨a,mem_adjoin_simple_self k a⟩ : B)

theorem radical_degree (hn : 0 < n) (hu : u^n ∈ E) :
    IsIntegral E u ∧ Module.finrank E E⟮u⟯ ≤ n := by
  let a : E := ⟨_,hu⟩
  let f := X^n - C a
  have hd : f.natDegree = n := by unfold f;rw [natDegree_sub_C,natDegree_X_pow]
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (hn.trans_eq hd.symm)
  have he : aeval u f = 0 := by
    unfold f
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hi : IsIntegral E u := IsAlgebraic.isIntegral ⟨f,hf,he⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact ⟨hi,(natDegree_le_of_dvd (minpoly.dvd E u he) hf).trans_eq hd⟩

theorem radical_full [IsGalois K L] (s : FullStage L E)
    (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hn : 0 < n) (hl : n < 7) (hu : u^n ∈ E) :
    FullStage L (E⟮u⟯.restrictScalars k) := by
  obtain ⟨hi,hb⟩ := radical_degree hn hu
  letI := IntermediateField.adjoin.finiteDimensional hi
  exact s.small π _ (radical_step hn hu) (hb.trans_lt hl)

end Septic.Motions
