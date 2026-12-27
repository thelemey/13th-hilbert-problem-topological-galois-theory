import Septic.CubicMotion

/-! Записка 42, §7. Кубический шаг имеет степень три даже
после присоединения квадратного корня дискриминанта. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero Ω]

omit [CharZero Ω] in
theorem degree_of_three_images [CharZero K] {s : Ω} {c : K} (hs : s^3 = algebraMap K Ω c)
    (τ : Fin 3 → (Ω ≃ₐ[K] Ω)) (hi : Function.Injective (fun i => τ i s)) :
    IsIntegral K s ∧ (minpoly K s).natDegree = 3 := by
  classical
  have he : aeval s (X^3 - C c) = 0 := by simp [hs]
  have hm := monic_X_pow_sub_C c (by decide : (3 : ℕ) ≠ 0)
  have hn : IsIntegral K s := ⟨_,hm,he⟩
  refine ⟨hn,le_antisymm ?_ ?_⟩
  · exact (natDegree_le_of_dvd (minpoly.dvd K s he) hm.ne_zero).trans_eq natDegree_X_pow_sub_C
  · let f (i : Fin 3) : (minpoly K s).rootSet Ω := ⟨τ i s,by
      rw [mem_rootSet_of_ne (minpoly.ne_zero hn),aeval_algHom_apply,minpoly.aeval,map_zero]⟩
    have hc : Fintype.card ((minpoly K s).rootSet Ω) = (minpoly K s).natDegree :=
      card_rootSet_eq_natDegree (minpoly.irreducible hn).separable (IsAlgClosed.splits_codomain _)
    rw [← hc]
    simpa using Fintype.card_le_of_injective f (fun _ _ h => hi (congrArg Subtype.val h))

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k Ω]
    {a b c s : Ω} {x : Label → Ω}

theorem cube_degree (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (hs : s^3 = c) :
    let B := orientedBase k a b c x
    IsIntegral B s ∧ (minpoly B s).natDegree = 3 ∧ Module.finrank B B⟮s⟯ = 3 := by
  intro B
  obtain ⟨ζ,hζ,hn⟩ := cube_unity k
  let z := algebraMap k Ω ζ
  have hz : z^3 = 1 := by rw [← map_pow,hζ,map_one]
  have ho : z ≠ 1 := (map_ne_one_iff _ (algebraMap k Ω).injective).mpr hn
  have hz0 : z ≠ 0 := by intro hh; rw [hh] at hz; norm_num at hz
  have hz2 : z^2 ≠ 1 := by
    intro he
    apply ho
    have hu : z^3 = z^2 * z := pow_succ _ _
    rwa [hz,he,one_mul,eq_comm] at hu
  have hd : z^2 ≠ z := by
    rw [sq]
    exact fun hh => ho (mul_right_cancel₀ hz0 (hh.trans (one_mul _).symm))
  have hs0 : s ≠ 0 := (cube_independent h hs).ne_zero 2
  obtain ⟨σ,hσ⟩ := cube_motion h hx ht hs hζ
  obtain ⟨τ,hτ⟩ := cube_motion h hx ht hs
    (show (ζ^2)^3 = 1 by rw [← pow_mul,Nat.mul_comm,pow_mul,hζ,one_pow])
  have ht' : τ s = z*s := by
    rw [hτ,map_pow,← pow_mul,show (2 : ℕ)*2 = 3+1 from rfl,pow_succ,hz,one_mul]
  have hi : Function.Injective (fun i : Fin 3 => (![1,τ,σ] i) s) := by
    have h₁ : z*s ≠ s := fun he => ho (mul_right_cancel₀ hs0 (he.trans (one_mul _).symm))
    have h₂ : z^2*s ≠ s := fun he => hz2 (mul_right_cancel₀ hs0 (he.trans (one_mul _).symm))
    have h₃ : z^2*s ≠ z*s := fun he => hd (mul_right_cancel₀ hs0 he)
    change σ s = z^2*s at hσ
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ht',hσ,h₁,h₁.symm,h₂,h₂.symm,h₃,h₃.symm]
  let c' : B := ⟨c,coeff_le_oriented k a b c x
    (subset_adjoin k _ (Set.mem_range_self (f := ![a,b,c]) 2))⟩
  obtain ⟨hm,he⟩ := degree_of_three_images (K := B) (c := c') hs ![1,τ,σ] hi
  exact ⟨hm,he,(IntermediateField.adjoin.finrank hm).trans he⟩

end Septic
