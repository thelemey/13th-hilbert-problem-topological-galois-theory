import Septic.PriceOrbitDegree

/-! Записка 58. §3. НОК порядков инерции и обе делимости формулы (2). -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}
    {r : ℕ} {a : D}
open MulAction Ninety Pic
open scoped Septic.Ninety

/-- Неветвящиеся места можно включать в НОК, поскольку их множитель равен единице. -/
noncomputable def branchOrders (F : IntermediateField k D) : Finset ℕ :=
  (range (Nat.card (D ≃ₐ[F] D) + 1)).filter fun e =>
    e ≠ 1 ∧ ∃ w : Place k D, Nat.card (inertia F w) = e

noncomputable def branchLcm (F : IntermediateField k D) := (branchOrders F).lcm id

variable {F : IntermediateField k D} [FiniteDimensional F D] {s : ℕ}

theorem branchLcm_dvd : branchLcm F ∣ s ↔ ∀ w : Place k D, Nat.card (inertia F w) ∣ s := by
  constructor
  · intro h w
    by_cases hw : Nat.card (inertia F w) = 1
    · rw [hw];exact one_dvd _
    have hl := Nat.card_le_card_of_injective (inertia F w).subtype Subtype.val_injective
    have hm : Nat.card (inertia F w) ∈ branchOrders F :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),hw,w,rfl⟩
    exact (dvd_lcm (f:=id) hm).trans h
  intro h
  apply Finset.lcm_dvd
  intro e he
  obtain ⟨w,rfl⟩ := (mem_filter.mp he).2.2
  exact h w

theorem lcm_card : branchLcm F ∣ Nat.card (D ≃ₐ[F] D) :=
  branchLcm_dvd.mpr fun w => ⟨_,(orbit_card F w).symm.trans (mul_comm _ _)⟩

theorem Bundle.branch (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g z, π g z = τ g z)
    (h : Bundle τ r) : Nat.card G / branchLcm F ∣ r := by
  rw [Nat.card_congr π.toEquiv]
  apply h.orbits π hπ
  intro w
  have hl := lcm_card (F:=F)
  apply divisor_of_product hl (Nat.pos_of_dvd_of_pos hl Nat.card_pos)
  have he := Nat.mul_dvd_mul_left (Nat.card (orbit (D ≃ₐ[F] D) w))
    ((branchLcm_dvd (F:=F)).mp (dvd_refl _) w)
  rwa [orbit_card] at he

theorem lcm_exponent [IsAlgClosed k] [CharZero k] (hc : CurveField k D)
    (π : G ≃* (D ≃ₐ[F] D)) : branchLcm F ∣ Monoid.exponent G := by
  apply branchLcm_dvd.mpr
  intro w
  obtain ⟨g,hg⟩ := generator (D:=F) (w:=w) hc
  rw [← hg,Monoid.exponent_eq_of_mulEquiv π]
  exact (Monoid.order_dvd_exponent g).trans
    (Monoid.exponent_dvd_of_monoidHom (inertia F w).subtype Subtype.val_injective)

theorem Bundle.formula_two [IsAlgClosed k] [CharZero k] [Finite G] (hc : CurveField k D)
    (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g z, π g z = τ g z) (h : Bundle τ r) :
    Nat.card G / Monoid.exponent G ∣ Nat.card G / branchLcm F ∧ Nat.card G / branchLcm F ∣ r := by
  refine ⟨?_,h.branch π hπ⟩
  apply divisor_of_product Group.exponent_dvd_nat_card
    (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
  have hl : branchLcm F ∣ Nat.card G := by rw [Nat.card_congr π.toEquiv];exact lcm_card
  have he := Nat.mul_dvd_mul_left (Nat.card G / branchLcm F) (lcm_exponent hc π)
  rwa [Nat.div_mul_cancel hl] at he

end Septic.Price
