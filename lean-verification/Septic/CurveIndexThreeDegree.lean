import Septic.CurveIndexSaturation
import Septic.CurveIndexOutsideDegree

/-! Записка 04. §6. Остаток степени определяется ровно тремя коэффициентами. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {F : IntermediateField k D} {w u : Point k D}
    {m e i j : ℕ} {S T : Finset (Point k D)}
open Threshold
variable {v : Point k D}
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}
    {f : Valuation D ℤᵐ⁰ → ℤ}

theorem sheet_stable [Finite (Deck F)] {g : Deck F} (hu : u ∈ sheet F w) :
    g • u ∈ sheet F w := by
  rw [← sheet_same hu]
  exact in_sheet.mpr ⟨g,rfl⟩

theorem sheet_sum [Finite (Deck F)] (π : G ≃* Deck F)
    (hπ : ∀ g y, π g y = τ g y) (hf : Preserved τ f) (w : Point k D) :
    (∑ y ∈ sheet F w, f y.val) = (sheet F w).card * f w.val := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro y hy
  obtain ⟨g,rfl⟩ := in_sheet.mp hy
  exact moved_coeff π hπ hf g w

variable [CharZero k] [CharZero D] [IsAlgClosed k] [FiniteDimensional F D] [IsGalois F D]

theorem three_degree (h : CurveField k D)
    (π : G ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f m)
    (hc : Nat.card (Deck F) = 2520)
    (hw : Nat.card (inertia F w) = e) (hu : Nat.card (inertia F u) = i)
    (hv : Nat.card (inertia F v) = j) (h₁ : e < i) (h₂ : i < j)
    (hg : 2 * (gapGenus k D:ℤ) - 2 + 5040 =
      7560 - (↑(2520 / e : ℕ) + ↑(2520 / i : ℕ) + ↑(2520 / j : ℕ))) :
    (2520:ℤ) ∣ (m:ℤ) -
      (↑(2520 / e : ℕ) * f w.val + ↑(2520 / i : ℕ) * f u.val + ↑(2520 / j : ℕ) * f v.val) := by
  let R := sheet F w ∪ sheet F u ∪ sheet F v
  have hs : ∀ w ∈ R, ∀ g : Deck F, g • w ∈ R := by
    intro x hx g
    simp only [R,mem_union] at hx ⊢
    exact hx.imp (fun hl => hl.imp sheet_stable sheet_stable) sheet_stable
  have hh : (∑ y ∈ R, excess F y) = 2 * (gapGenus k D:ℤ) - 2 + 2 * finrank F D := by
    have hr : finrank F D = 2520 := (IsGalois.card_aut_eq_finrank F D).symm.trans hc
    unfold R
    rw [union_three _ hw hu hv h₁ h₂,sheet_excess,sheet_excess,sheet_excess,
      sheet_size hw,sheet_size hu,sheet_size hv,hc,hr]
    omega
  have ht := outside_degree π hπ hf hd hs (fun _ hx => exhausted h hh hx)
  unfold R at ht
  rwa [union_three _ hw hu hv h₁ h₂,sheet_sum π hπ hf,sheet_sum π hπ hf,sheet_sum π hπ hf,
    sheet_size hw,sheet_size hu,sheet_size hv,hc] at ht

end Septic.CurveIndex
