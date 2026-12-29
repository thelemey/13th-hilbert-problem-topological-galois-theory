import Septic.FormGap

/-! Записка 49, §7. Понижение порядка полюса вычитанием старшего члена. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

def Away (F : Type) [Field F] [Algebra F M] (v : Valuation M ℤᵐ⁰) (a : M) : Prop :=
  ∀ w, CurvePlace F w → w ≠ v → w a ≤ 1

theorem Away.mul {a t : M} (ha : Away F v a) (ht : Away F v t) : Away F v (a*t) :=
  fun w hw he => by
    rw [map_mul]
    exact mul_le_one₀ (ha w hw he) zero_le' (ht w hw he)

theorem Away.pow (ha : Away F v a) (m : ℕ) : Away F v (a^m) :=
  fun w hw he => by rw [map_pow]; exact pow_le_one₀ zero_le' (ha w hw he)

theorem away_const (c : F) : Away F v (algebraMap F M c) := fun _ hw _ => hw.2 _

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem Away.pole (hv : CurvePlace F v) (ha : Away F v a) (hn : a ≠ 0) :
    ∃ m, SinglePole F v m a := by
  have he : placeOrder v a ≤ 0 := by
    by_contra! hh
    have hu := (order_pos v hn).mp hh
    exact hu.ne (h.no_small hv hn fun w hw => by
      by_cases hw' : w = v
      · exact hw' ▸ hu.le
      exact ha w hw hw')
  exact ⟨(-placeOrder v a).toNat,hn,by omega,ha⟩

theorem SinglePole.reduce {t : M} {m : ℕ} (hv : CurvePlace F v)
    (ht : SinglePole F v m t) (ha : SinglePole F v m a) :
    ∃ c : F, let r := t - algebraMap F M c * a
             r = 0 ∨ ∃ l < m, SinglePole F v l r := by
  have he : v (t/a) = 1 :=
    val_one_of_order (div_ne_zero ht.1 ha.1) (by rw [order_div _ ht.1 ha.1,ht.2.1,ha.2.1,sub_self])
  obtain ⟨c,hc⟩ := h.residue hv he.le
  let r := t - algebraMap F M c * a
  refine ⟨c,?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  have hi : Away F v r := fun w hw hn =>
    w.map_sub_le (ht.2.2 w hw hn) ((away_const c).mul (show Away F v a from ha.2.2) w hw hn)
  obtain ⟨l,hl⟩ := hi.pole h hv hr
  have hh : v (r/a) < 1 := by
    unfold r
    rw [sub_div,mul_div_cancel_right₀ _ ha.1]
    exact hc
  have ho := (order_pos v (div_ne_zero hr ha.1)).mpr hh
  rw [order_div _ hr ha.1,hl.2.1,ha.2.1] at ho
  exact Or.inr ⟨l,by omega,hl⟩

end Septic
