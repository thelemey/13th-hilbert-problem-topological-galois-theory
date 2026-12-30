import Septic.TorusSplitting

/-! Записка 57. §2. Характеры элементарной абелевой двойки. Ортогональность и обратимость преобразования Уолша. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {d m t : ℕ}

def pairing (a b : Bits d) : ZMod 2 := ∑ i, a i * b i

theorem pairing_comm (a b : Bits d) : pairing a b = pairing b a := by
  simp only [pairing,mul_comm]

theorem pairing_add (a b c : Bits d) : pairing a (b+c) = pairing a b + pairing a c := by
  simp only [pairing,Pi.add_apply,mul_add,sum_add_distrib]

theorem pairing_bit (a : Bits d) (i : Fin d) : pairing a (bit i) = a i := by
  simp [pairing,bit]

theorem two_bits (a : ZMod 2) : a+a = 0 := by revert a;decide

theorem signed_sum {ι : Type} [Fintype ι] (a : ZMod 2) (f : ι → Ω) :
    signed a (∑ i, f i) = ∑ i, signed a (f i) := by
  unfold signed
  by_cases h : a = 0 <;> simp [h]

noncomputable def walsh (x : Bits d → Ω) (a : Bits d) : Ω :=
  ∑ b, signed (pairing a b) (x b)

theorem walsh_shift (x : Bits d → Ω) (a b : Bits d) :
    walsh (fun t => x (t+b)) a = signed (pairing a b) (walsh x a) := by
  unfold walsh
  rw [signed_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight b)]
  apply sum_congr rfl
  intro t _
  change signed _ _ = signed _ (signed (pairing a (t+b)) (x (t+b)))
  rw [← signed_add,pairing_add,add_left_comm, two_bits, add_zero]

theorem walsh_orthogonal [CharZero Ω] (z : Ω) (a b : Bits d) (h : a ≠ b) :
    ∑ t, signed (pairing a t + pairing b t) z = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : a i + b i = 1 := by
    rcases bit_cases (a i) with h₁|h₁ <;> rcases bit_cases (b i) with h₂|h₂ <;>
      simp_all
  let f (t : Bits d) := signed (pairing a t + pairing b t) z
  have hh (t) : f (t + bit i) = -f t := by
    unfold f
    rw [pairing_add,pairing_add,pairing_bit,pairing_bit,
      show pairing a t + a i + (pairing b t + b i) =
        (a i + b i) + (pairing a t + pairing b t) by ac_rfl,he,signed_add]
    simp [signed]
  have hs : (∑ t, f t) = -∑ t, f t := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (bit i)) f]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ => hh t
  apply (mul_eq_zero.mp (show (2:Ω) * ∑ t, f t = 0 by linear_combination hs)).resolve_left
  norm_num

theorem walsh_twice [CharZero Ω] (x : Bits d → Ω) (a : Bits d) :
    walsh (walsh x) a = 2^d * x a := by
  simp only [walsh,signed_sum,← signed_add]
  rw [sum_comm,sum_eq_single a]
  · simp [pairing_comm a,two_bits,signed,nsmul_eq_mul]
  · intro b _ hb
    simp_rw [show ∀ t, pairing t b = pairing b t from fun t => pairing_comm t b]
    exact walsh_orthogonal (x b) a b (Ne.symm hb)
  simp

theorem walsh_mem {x : Bits d → Ω} (h : ∀ i, x i ∈ E) (a : Bits d) :
    walsh x a ∈ E :=
  E.sum_mem fun b _ => (signed_mem _).mpr (h b)

theorem walsh_back [CharZero Ω] {x : Bits d → Ω} (h : ∀ i, walsh x i ∈ E)
    (a : Bits d) : x a ∈ E := by
  have he := E.div_mem (walsh_mem h a) (pow_mem (ofNat_mem E 2) d)
  rwa [walsh_twice,mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (2:Ω) ≠ 0))] at he

end Septic.Torus
