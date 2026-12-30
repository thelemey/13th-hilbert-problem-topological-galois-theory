import Septic.TorusFourier

/-! Записка 57. §4. Обратимость преобразования Фурье на независимых циклах. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n p m t : ℕ} [NeZero p] (e : Fin n ≃ Tracks p m t)
    (χ : RootCharacter k p) {x : Fin n → Ω}

theorem character_sum (a : ZMod p) :
    (∑ r : ZMod p, χ.val (r*a)) = if a = 0 then (p:k) else 0 := by
  by_cases ha : a = 0
  · simp [ha,χ.zero,ZMod.card]
  rw [if_neg ha]
  let S := ∑ r : ZMod p, χ.val (r*a)
  have he : S = S * χ.val a := by
    unfold S
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod p)) (fun r => χ.val (r*a))]
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Equiv.coe_addRight,add_mul,one_mul,χ.add]
  exact (mul_eq_zero.mp (show S * (1 - χ.val a) = 0 by rw [mul_sub,mul_one,← he,sub_self])).resolve_right
    (sub_ne_zero.mpr (by rw [← χ.zero];exact χ.inj.ne (Ne.symm ha)))

theorem invert_frequency (x : Fin n → Ω) (j : Fin m) (a : ZMod p) :
    (∑ r : ZMod p, algebraMap k Ω (χ.val (r*a)) * frequency e χ x j r) =
      (p:Ω) * x (e.symm (.inl (j,a))) := by
  simp only [frequency,mul_sum]
  rw [sum_comm]
  have he (b : ZMod p) :
      (∑ r : ZMod p, algebraMap k Ω (χ.val (r*a)) *
        (algebraMap k Ω (χ.val (-(r*b))) * x (e.symm (.inl (j,b))))) =
      (if b = a then (p:Ω) else 0) * x (e.symm (.inl (j,b))) := by
    simp only [← mul_assoc,← map_mul,← χ.add,← sub_eq_add_neg,← mul_sub]
    rw [← sum_mul,← map_sum,character_sum]
    by_cases h : a = b
    · subst b;simp
    simp [sub_ne_zero.mpr h,Ne.symm h]
  simp [he]

noncomputable def spectrum (x : Fin n → Ω) (i : Fin n) : Ω :=
  match e i with
  | .inl (j,r) => frequency e χ x j r
  | .inr _ => x i

theorem spectrum_block (x : Fin n → Ω) (j : Fin m) (r : ZMod p) :
    spectrum e χ x (e.symm (.inl (j,r))) = frequency e χ x j r := by simp [spectrum]

theorem spectrum_field [CharZero Ω] (x : Fin n → Ω) :
    generated k (spectrum e χ x) = generated k x := by
  apply le_antisymm <;> apply adjoin_le_iff.mpr <;> rintro _ ⟨i,rfl⟩
  · let D := generated k x
    unfold spectrum
    split
    · exact D.sum_mem fun a _ => D.mul_mem (D.algebraMap_mem _) (inside k x _).property
    exact (inside k x i).property
  let U := generated k (spectrum e χ x)
  have hm (i) : spectrum e χ x i ∈ U := (inside k (spectrum e χ x) i).property
  obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
  · have hh : (p:Ω) * x (e.symm (.inl (j,a))) ∈ U := by
      rw [← invert_frequency e χ]
      apply U.sum_mem
      intro r _
      rw [← spectrum_block]
      exact U.mul_mem (U.algebraMap_mem _) (hm _)
    have hz := U.div_mem hh (U.natCast_mem p)
    rwa [mul_div_cancel_left₀ _ (show (p:Ω) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne p))] at hz
  simpa [spectrum] using hm (e.symm (.inr l))

end Septic.Torus
