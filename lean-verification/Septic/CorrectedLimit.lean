import Septic.CorrectedChart

/-! Записка 45, §§7–8. На отмеченной метке произведение z_i(t_i-q)
редуцируется в нуль, даже когда сам элемент z_i имеет полюс. -/
namespace Septic
variable {M : Type} [Field M] {p q β : M} {x t z : Label → M}
    {V : ValuationSubring M} {u : Label → Resid V} {v b : Resid V}

def signedValue (A : Finset Label) (u : Label → M) (v : M) (i : Label) :=
  if i ∈ A then u i-v else -(u i-v)

theorem reduces_factor (hp : Reduces V p v) (hq : Reduces V q v)
    (hb : Reduces V β b) (ht : ∀ i, Reduces V (t i) (u i)) (i : Label) :
    Reduces V (chartFactor p q β (t i)) 1 := by
  simpa only [chartFactor,sub_self,zero_mul,sub_zero] using
    (Reduces.one V).sub (((hp.sub hq).mul hb).mul ((ht i).sub hp))

theorem corrected_limit [CharZero (Resid V)] (A : Finset Label)
    (hp : Reduces V p v) (hq : Reduces V q v) (hb : Reduces V β b)
    (ht : ∀ i, Reduces V (t i) (u i))
    (hw : ∀ i, Reduces V (z i*(t i-q)) (signedValue A u v i)) (i : Label) :
    Reduces V (correctedChart p q β t z i) (repeated A u v i) := by
  have hh := hq.add ((((ht i).sub hq).add (hw i)).div
    ((Reduces.ofNat V 2).mul (reduces_factor hp hq hb ht i)) (mul_ne_zero two_ne_zero one_ne_zero))
  rw [mul_one] at hh
  by_cases hi : i ∈ A
  · rw [signedValue,if_pos hi,← two_mul,mul_div_cancel_left₀ _ two_ne_zero,
      add_sub_cancel] at hh
    rwa [repeated,if_pos hi]
  · simpa [correctedChart,signedValue,repeated,hi] using hh

theorem corrected_alternative [CharZero M] [CharZero (Resid V)] (A : Finset Label)
    (hp : Reduces V p v) (hq : Reduces V q v) (hb : Reduces V β b)
    (ht : ∀ i, Reduces V (t i) (u i)) (hi : Function.Injective u)
    (hw : ∀ i, Reduces V (z i*(t i-q)) (signedValue A u v i))
    (hpq : p-q ≠ 0) (hz : ∀ i, z i ^ 2 * (t i-q) = (1+(p-q)^2*β)*(t i-p))
    (hx : Hamilton x) (hn : ∃ i, x i ≠ 0) (he : ProjectivePair x z) :
    Hamiltonian (repeated A u v) ∨ Hamiltonian (repeated Aᶜ u v) := by
  have hw' (i) : Reduces V ((-z i)*(t i-q)) (signedValue Aᶜ u v i) := by
    by_cases h : i ∈ A <;> simpa [signedValue,h,neg_mul] using (hw i).negative
  have h₀ (i) := (reduces_factor hp hq hb ht i).ne_zero one_ne_zero
  exact reduce_two_charts hx hn (he.trans (corrected_graph hpq h₀ hz)).symm
    (he.trans (corrected_minus hpq h₀ hz)).symm (corrected_limit A hp hq hb ht hw)
    (corrected_limit Aᶜ hp hq hb ht hw') (joint_separation A v hi)

end Septic
