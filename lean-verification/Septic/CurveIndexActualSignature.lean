import Septic.CurveIndexSignature
import Septic.CurveIndexSmallGenus
import Septic.CurveIndexSmallImage
import Septic.PriceActionSignature

/-! Записка 04. §5. Сигнатура действительного накрытия кривых и ограничение на все сечения. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
open Equiv
variable [Finite G] [IsAlgClosed k] [CharZero k] [CharZero D]
    {r : ℕ} {V : Submodule k D}

theorem actual_signature [FiniteDimensional F D] [IsGalois F D]
    (e : G ≃* A7) (h : CurveField k D) (hi : Function.Injective τ)
    (π : G ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (hp : 0 < m) (hm : m < 90) (hb : Bundle τ m) :
    gapGenus k F = 0 ∧
    (∃ es, Rows m (gapGenus k D) es ∧
      (∀ i ∈ es, ∃ w : Point k D, Nat.card (inertia F w) = i) ∧
      (∀ w : Point k D, Nat.card (inertia F w) ≠ 1 → Nat.card (inertia F w) ∈ es)) ∧
    ∃ f, Degree k f m ∧ Preserved τ f ∧ FiniteDimensional k (divisorSpace k f) ∧
      10 ≤ finrank k (divisorSpace k f) ∧
      (169 < gapGenus k D → finrank k (divisorSpace k f) ≤ 13) := by
  obtain ⟨f,hd,hf,hv,hfin⟩ := hb.system h
  have hn := ten_sections e h hi hp hm hd hf (seriesAction hf) LinearMap.id
    Function.injective_id (fun _ _ => rfl)
  let r := finrank k (divisorSpace k f) - 1
  have hl : 9 ≤ r := by unfold r;omega
  have hu := small_castel (r:=r) e h hd (le_refl _) hi (fun g _ hx => hf.stable g hx)
    hm (by omega) (by unfold r;omega)
  obtain ⟨S,T,q⟩ := Threshold.ramification h (Threshold.base_curve (D:=F) h)
  obtain ⟨es,he,hs,hr⟩ := ramification_signature h q
  have hc : Nat.card G = 2520 := by
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin];decide
  have hD : finrank F D = 2520 := by
    rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr π.toEquiv,hc]
  rw [hD] at hr
  have ha (i) (hi : i ∈ es) : i ∈ allowed := by
    obtain ⟨ht,w,hw⟩ := he i hi
    obtain ⟨g,hg⟩ := Ninety.generator (D:=F) (w:=w) h
    have hh := seven_orders (e (π.symm g.val))
    rw [MulEquiv.orderOf_eq,MulEquiv.orderOf_eq,Subgroup.orderOf_coe,hg,hw] at hh
    simp [allowed];omega
  have ht : 2520 ∣ m * joinOrders es := by
    have h₁ : branchLcm F ∣ joinOrders es := by
      apply branchLcm_dvd.mpr
      intro w
      by_cases hw : Nat.card (inertia F w) = 1
      · rw [hw];exact one_dvd _
      exact joinOrders_dvd.mp (dvd_refl _) _ (hs w hw)
    have h₂ : branchLcm F ∣ Nat.card G := by rw [Nat.card_congr π.toEquiv];exact lcm_card
    have h₃ := Nat.mul_dvd_mul (hb.branch π hπ) h₁
    rwa [Nat.div_mul_cancel h₂,hc] at h₃
  obtain ⟨h₀,h₁,l,hl',hl''⟩ := signature_cases hp hm hl (two_le_genus hp hm ha ht hr) ha ht hr hu
  refine ⟨h₀,⟨l,hl'',fun i h' => (he i (hl'.mem_iff.mp h')).2,
    fun w hw => hl'.mem_iff.mpr (hs w hw)⟩,f,hd,hf,hfin,hn,?_⟩
  unfold r at h₁
  omega

end Septic.CurveIndex
