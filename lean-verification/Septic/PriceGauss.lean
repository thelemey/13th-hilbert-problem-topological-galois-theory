import Septic.PricePeak

/-! Записка 58. §2. Максимальное нормирование коэффициентов произведения и обратная оценка для частного. -/
namespace Septic.Price
open MvPolynomial Finset
open scoped Classical
variable {K Γ ι : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {p q : MvPolynomial ι K} {v : Valuation K Γ} {m : MonomialOrder ι}
    {a b : ι →₀ ℕ}

theorem Peak.product (hp : Peak v m p a) (hq : Peak v m q b) :
    v (coeff (a+b) (p*q)) = v (coeff a p) * v (coeff b q) := by
  let f (z : (ι →₀ ℕ) × (ι →₀ ℕ)) := coeff z.1 p * coeff z.2 q
  have he : v (f (a,b)) = v (coeff a p) * v (coeff b q) := map_mul v _ _
  rw [coeff_mul,← he]
  apply v.map_sum_eq_of_lt (f:=f) (j:=(a,b)) (mem_antidiagonal.mpr rfl)
    (he.trans_ne (mul_ne_zero hp.nz hq.nz))
  rintro ⟨c,d⟩ hh
  have diff {α : Type} {s : Finset α} {i j : α} (h : i ∈ s \ {j}) : i ∈ s ∧ i ≠ j :=
    ⟨(mem_sdiff.mp h).1,fun e => (mem_sdiff.mp h).2 (mem_singleton.mpr e)⟩
  obtain ⟨hc,hn⟩ := diff hh
  have hs : c+d = a+b := mem_antidiagonal.mp hc
  change v (coeff c p * coeff d q) < _
  rw [he,map_mul]
  rcases (hp.bound c).eq_or_lt with h|h
  · rw [h]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr hp.nz)
    exact (hq.bound d).lt_of_ne (fun h' => hn (hp.unique_pair hq hs h h'))
  exact (mul_le_mul_of_nonneg_left (hq.bound d) (zero_le')).trans_lt
    (mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hq.nz))

theorem gauss_bound (m : MonomialOrder ι) (i j : ι →₀ ℕ) {c : Γ}
    (h : ∀ t, v (coeff t (p*q)) ≤ c) :
    v (coeff i p) * v (coeff j q) ≤ c := by
  by_cases hp : p = 0
  · rw [hp,coeff_zero,map_zero,zero_mul];exact zero_le'
  by_cases hq : q = 0
  · rw [hq,coeff_zero,map_zero,mul_zero];exact zero_le'
  obtain ⟨a,ha⟩ := peak_exists v m hp
  obtain ⟨b,hb⟩ := peak_exists v m hq
  exact (mul_le_mul (ha.bound i) (hb.bound j) (zero_le') (zero_le')).trans
    ((ha.product hb).symm.trans_le (h _))

end Septic.Price
