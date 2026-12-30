import Septic.PriceBranchData

/-! Записка 58. §§3, 8. Сигнатура точного действия группы на поле кривой. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}

theorem action_signature (h : CurveField k M) (hi : Function.Injective τ) :
    ∃ (g₀ : ℕ) (es : List ℕ), RH (Nat.card G) (gapGenus k M) g₀ es ∧
      (∀ e ∈ es, 2 ≤ e ∧ ∃ g : G, orderOf g = e) ∧
      (∀ m, Bundle τ m → Nat.card G ∣ m * joinOrders es) := by
  let D := fixedField τ.range
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  letI : FiniteDimensional D M :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range M) M)
  letI : IsGalois D M := inferInstanceAs (IsGalois (FixedPoints.subfield τ.range M) M)
  let π : G ≃* (M ≃ₐ[D] M) :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv τ.range M)
  obtain ⟨S,T,r⟩ := Threshold.ramification h (Threshold.base_curve (D:=D) h)
  obtain ⟨es,he,hs,hr⟩ := ramification_signature h r
  have hc : Nat.card G = finrank D M := (Nat.card_congr π.toEquiv).trans
    (IsGalois.card_aut_eq_finrank D M)
  refine ⟨gapGenus k D,es,hc.symm ▸ hr,?_,?_⟩
  · intro e hw
    obtain ⟨hp,w,hw'⟩ := he e hw
    obtain ⟨g,hg⟩ := Ninety.generator (D:=D) (w:=w) h
    exact ⟨hp,π.symm g.val,by rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,hg,hw']⟩
  intro m hb
  have hl : branchLcm D ∣ joinOrders es := by
    apply branchLcm_dvd.mpr
    intro w
    by_cases hw : Nat.card (Ninety.inertia D w) = 1
    · rw [hw];exact one_dvd _
    exact joinOrders_dvd.mp (dvd_refl _) _ (hs w hw)
  have hd : branchLcm D ∣ Nat.card G := by rw [Nat.card_congr π.toEquiv];exact lcm_card
  have hm := Nat.mul_dvd_mul (hb.branch π (fun _ _ => rfl)) hl
  rwa [Nat.div_mul_cancel hd] at hm

end Septic.Price
