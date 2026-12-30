import Septic.CurveIndexLastRows
import Septic.CurveIndexOddCoefficient
import Septic.CurveIndexThreeDegree
import Septic.CurveIndexResidues

/-! Записка 04. §6. Две строки с инерцией 2 и 4 исключаются без спинорного подъёма. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D] [IsGalois F D]

theorem only_356 (h : CurveField k D) (hi : Function.Injective τ)
    (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hp : 0 < m) (hm : m < 90) (hb : Bundle τ m) :
    m = 84 ∧ gapGenus k D = 379 ∧ gapGenus k F = 0 ∧
    (∀ i ∈ [3,5,6], ∃ w : Point k D, Nat.card (inertia F w) = i) ∧
    (∀ w : Point k D, Nat.card (inertia F w) ≠ 1 → Nat.card (inertia F w) ∈ [3,5,6]) ∧
    ∃ f, Degree k f m ∧ Preserved τ f ∧ FiniteDimensional k (divisorSpace k f) ∧
      finrank k (divisorSpace k f) = 10 := by
  obtain ⟨h₀,⟨es,hr,he,hs⟩,f,hd,hf,hfin,hn,hu⟩ :=
    last_rows (MulEquiv.refl A7) h hi π hπ hp hm hb
  have hc : Nat.card (Deck F) = 2520 := (Nat.card_congr π.symm.toEquiv).trans order_A7
  rcases hr with ⟨rfl,hg,rfl⟩|⟨rfl,hg,rfl⟩|⟨rfl,hg,rfl⟩
  · obtain ⟨x,hx⟩ := he 2 (by simp)
    obtain ⟨y,hy⟩ := he 5 (by simp)
    obtain ⟨v,hv⟩ := he 7 (by simp)
    have hh := three_degree h π hπ hf hd hc hx hy hv (by decide) (by decide) (by rw [hg];decide)
    norm_num at hh
    exact (odd_coefficient h hi π hπ hp hm hd hf hn hu (Or.inl hx)
      (row257 (a:=f x.val) (b:=f y.val) (c:=f v.val) hh).1).elim
  · obtain ⟨x,hx⟩ := he 3 (by simp)
    obtain ⟨y,hy⟩ := he 4 (by simp)
    obtain ⟨v,hv⟩ := he 5 (by simp)
    have hh := three_degree h π hπ hf hd hc hx hy hv (by decide) (by decide) (by rw [hg];decide)
    norm_num at hh
    have hh' := (row345 (a:=f x.val) (b:=f y.val) (c:=f v.val) hh).2.1
    exact (odd_coefficient h hi π hπ hp hm hd hf hn hu (Or.inr hy) (by omega)).elim
  refine ⟨rfl,hg,h₀,he,hs,f,hd,hf,hfin,?_⟩
  by_contra hne
  have hh := small_castel (r:=10) (MulEquiv.refl A7) h hd (le_refl _) hi
    (fun g _ hx => hf.stable g hx) hm (by decide) (by omega)
  rw [hg] at hh
  exact (by decide : ¬ 2 * 379 ≤ castelFormula 84 10) hh

end Septic.CurveIndex
