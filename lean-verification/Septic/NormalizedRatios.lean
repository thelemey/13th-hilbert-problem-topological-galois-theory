import Septic.RatioAction

/-! Записка 43, §6. Сумма отношений ненулевая по следу. После
деления на неё действие на координатах становится перестановочным. -/
namespace Septic
open Module

variable {E M T : Type} [Field E] [Field M] [Field T] [Algebra M T]
    {a : Label → M} {r : Label → T}

theorem RootRatios.sum_ne [CharZero M] [FiniteDimensional M T]
    (hr : RootRatios a r) (ha : IndependentSquares a) :
    ∑ i, r i ≠ 0 := by
  intro he
  have hh := congrArg (Algebra.trace M T) he
  rw [map_sum,map_zero,Finset.sum_eq_single 0] at hh
  · rw [hr.1,← map_one (algebraMap M T),Algebra.trace_algebraMap,nsmul_eq_mul,mul_one] at hh
    exact Nat.cast_ne_zero.mpr finrank_pos.ne' hh
  · intro j _ hj
    apply radical_trace ((pow_two _).symm.trans (hr.2 j))
    intro hs
    have hu := hs.mul (IsSquare.mul_self (a 0))
    rw [← mul_assoc,div_mul_cancel₀ _ (ha.ne 0)] at hu
    apply ha {j,0} ⟨j,by simp⟩
    rwa [Finset.prod_insert (by simpa using hj : j ∉ ({0} : Finset Label)),Finset.prod_singleton]
  · simp

def normalizedRoot (r : Label → T) (i : Label) := r i / ∑ j, r j

theorem normalized_permutation [Algebra E T]
    (γ : A7 →* (T ≃ₐ[E] T)) (h : ∀ g (i : Label), γ g (r i) = r (g • i) / r (g • (0 : Label)))
    (hn : ∀ i, r i ≠ 0) (g : A7) (i : Label) :
    γ g (normalizedRoot r i) = normalizedRoot r (g • i) := by
  have he : ∑ j : Label, r (g • j) = ∑ j, r j := Equiv.sum_comp g.val r
  simp only [normalizedRoot,map_div₀,map_sum,h]
  have hs : (∑ j : Label, r (g • j) / r (g • (0 : Label))) = (∑ j, r j) / r (g • (0 : Label)) := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,he]
  rw [hs,div_div_div_cancel_right₀ (hn _)]

theorem normalized_square [CharZero M] [FiniteDimensional M T]
    (hr : RootRatios a r) (ha : IndependentSquares a) :
    ∃ c : T, c ≠ 0 ∧ ∀ i, normalizedRoot r i ^ 2 = c * algebraMap M T (a i) := by
  refine ⟨((algebraMap M T (a 0)) * (∑ j, r j)^2)⁻¹,
    inv_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (ha.ne 0)) (pow_ne_zero _ (hr.sum_ne ha))),?_⟩
  intro i
  rw [normalizedRoot,div_pow,hr.2,map_div₀,div_div]
  rw [div_eq_mul_inv,mul_comm]

end Septic
