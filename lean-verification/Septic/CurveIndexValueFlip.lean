import Septic.CurveIndexScaleValues

/-! Записка 04. §6. Остаток три над шестёркой даёт знак минус на нормированных значениях. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
open Threshold.Fano
variable {d : Array3 k}

variable [IsAlgClosed k] [CharZero k] [FiniteDimensional F D]

theorem scale_sign (h : CurveField k D) (t : inertia F w) (ht : orderOf t = 6)
    (ha : a ≠ 0) (ho : placeOrder w.val a % 6 = 3) : Value w (t.val a / a) (-1) := by
  obtain ⟨χ,hi,hχ⟩ := tame h F w
  have he : χ t ^ (6:ℕ) = 1 := by rw [← map_pow,← ht,pow_orderOf_eq_one,map_one]
  have hs : χ t ^ (3:ℕ) = -1 := by
    have hh : (χ t ^ (3:ℕ)) ^ (2:ℕ) = 1 := by rw [← pow_mul];exact he
    apply (sq_eq_one_iff.mp hh).resolve_left
    intro hn
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hn
    rw [orderOf_injective χ hi,ht] at hd
    exact (by decide : ¬ 6 ∣ (3:ℕ)) hd
  have hp : χ t ≠ 0 := by
    intro hn
    rw [hn,zero_pow (by decide : 6 ≠ 0)] at he
    exact zero_ne_one he
  have hz : placeOrder w.val a = 3 + 6 * (placeOrder w.val a / 6) := by omega
  have hh := hχ t a ha
  rw [hz,zpow_add₀ hp,zpow_mul,show χ t ^ (6:ℤ) = 1 from (zpow_natCast (χ t) 6).trans he,
    one_zpow,mul_one,show χ t ^ (3:ℤ) = -1 from (zpow_natCast (χ t) 3).trans hs] at hh
  exact hh

theorem Values.flip (hv : Values w a c d) (hc : SectionArray τ f c)
    (h : CurveField k D) (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (t : inertia F w) (ht : orderOf t = 6) (ha : a ≠ 0)
    (ho : placeOrder w.val a % 6 = 3) (i j l : Label) :
    d ((π.symm t.val).val i) ((π.symm t.val).val j) ((π.symm t.val).val l) = -d i j l := by
  have hu := same_value t (hv i j l)
  have he (y : D) : t.val y = τ (π.symm t.val) y := by rw [← hπ,π.apply_symm_apply]
  rw [map_mul,he (c i j l),hc.equivariant] at hu
  let g := (π.symm t.val).val
  have hh := vmul (scale_sign h t ht ha ho) (hv (g i) (g j) (g l))
  rw [← mul_assoc,div_mul_cancel₀ _ ha,neg_one_mul] at hh
  exact neg_eq_iff_eq_neg.mp (Ninety.unique hh hu)

end Septic.CurveIndex
