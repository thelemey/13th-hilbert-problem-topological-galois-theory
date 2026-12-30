import Septic.CurveIndexZeroOrbit

/-! Записка 04. §4. Квадрат отношения с порядком два против инерции порядка пять. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}

variable [IsAlgClosed k] [CharZero k]

theorem excludes_two [FiniteDimensional F D] (h : CurveField k D)
    (t : inertia F w) (ho : orderOf t = 5)
    (hz : z ≠ 0) (hs : z ∈ divisorSpace k f) (ha : a ≠ 0) (ht : a ∈ divisorSpace k f)
    (h₁ : zeros f z w = 1) (h₀ : zeros f a w = 0)
    (hi : t.val (z^2 / a^2) = z^2 / a^2) : False := by
  have he : placeOrder w.val (z^2 / a^2) = ((2 : ℕ) : ℤ) := order_two hz hs ha ht h₁ h₀
  have hd := fixes_power h t (div_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ ha))
    he (r:=1) (by rwa [pow_one])
  rw [ho] at hd
  exact (by decide : ¬ 5 ∣ 1 * (2 : ℕ)) hd

theorem small_section [Fintype G] [CharZero D] [FiniteDimensional F D]
    (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (hG : Nat.card G = 2520) (hH : Nat.card H = 360)
    (h₇ : ∀ g : G, orderOf g ≤ 7) (h₅ : ∀ g ∈ H, orderOf g ≤ 5)
    (h : CurveField k D) (hf : Preserved τ f) (hd : Degree k f m)
    (hp : 0 < m) (hm : m < 90) (hz : z ≠ 0) (hs : z ∈ divisorSpace k f)
    (hv : ∀ g ∈ H, τ g (z^2) = z^2) : False := by
  obtain ⟨T,ht,he⟩ := zeros_degree h hd hz hs
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne hp.ne')
  obtain ⟨t,ho⟩ := generator (D:=F) (w:=w) h
  let s := π.symm t.val
  have hh : orderOf s = orderOf t := by
    rw [show s = π.symm t.val from rfl,MulEquiv.orderOf_eq,Subgroup.orderOf_coe]
  let n (g : G) := zeros f (τ g z) w
  have h₀ : n 1 = zeros f z w := by simp [n]
  have hsum : ∑ g, n g ≤ orderOf s * m := by
    rw [hh,ho]
    exact zeros_sum π hπ hf w ht he
  obtain ⟨h₁,h₂,h₃,g,hg,h₄⟩ := low_weight (n:=n) hG hH h₅ (h₇ s) (same_coset hv)
    (h₀.symm ▸ Nat.pos_of_ne_zero hw) (zeros_generator π hπ w t) hsum hm
  have ha := (map_ne_zero_iff (τ g) (τ g).injective).mpr hz
  have hr := ratio_fixed hv h₁ hg
  rw [← hπ,show π s = t.val from π.apply_symm_apply _] at hr
  exact excludes_two h t (hh.symm.trans h₂) hz hs ha (hf.stable g hs)
    (h₀.symm.trans h₃) h₄ hr

end Septic.CurveIndex
