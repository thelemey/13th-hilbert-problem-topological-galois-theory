import Septic.CurveIndexActualSignature
import Septic.CurveIndexTwoFive

/-! Записка 04. §§5–6. Три оставшиеся возможности для исходной кривой. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
open Equiv
variable [Finite G] [IsAlgClosed k] [CharZero k] [CharZero D]
    {r : ℕ} {V : Submodule k D}

def Last (m g : ℕ) (es : List ℕ) : Prop :=
  (m = 72 ∧ g = 199 ∧ es = [2,5,7]) ∨
  (m = 84 ∧ g = 274 ∧ es = [3,4,5]) ∨
  (m = 84 ∧ g = 379 ∧ es = [3,5,6])

theorem last_rows [FiniteDimensional F D] [IsGalois F D]
    (e : G ≃* A7) (h : CurveField k D) (hi : Function.Injective τ)
    (π : G ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hp : 0 < m) (hm : m < 90) (hb : Bundle τ m) :
    gapGenus k F = 0 ∧
    (∃ es, Last m (gapGenus k D) es ∧
      (∀ i ∈ es, ∃ w : Point k D, Nat.card (inertia F w) = i) ∧
      (∀ w : Point k D, Nat.card (inertia F w) ≠ 1 → Nat.card (inertia F w) ∈ es)) ∧
    ∃ f, Degree k f m ∧ Preserved τ f ∧ FiniteDimensional k (divisorSpace k f) ∧
      10 ≤ finrank k (divisorSpace k f) ∧ finrank k (divisorSpace k f) ≤ 13 := by
  obtain ⟨h₀,⟨es,hr,he,hs⟩,f,hd,hf,hfin,hn,hu⟩ :=
    actual_signature e h hi π hπ hp hm hb
  have hh := Threshold.genus_gap (e.symm.trans π) h
  have hl : Last m (gapGenus k D) es := by
    rcases hr with ⟨_,hg,_⟩|⟨_,hg,rfl⟩|ht
    · omega
    · obtain ⟨w,hw⟩ := he 2 (by simp)
      obtain ⟨u,hu⟩ := he 5 (by simp)
      have := two_five (e.symm.trans π) h hw hu (by omega)
      omega
    exact ht
  have hg : 169 < gapGenus k D := by
    rcases hl with ⟨_,hg,_⟩|⟨_,hg,_⟩|⟨_,hg,_⟩ <;> omega
  exact ⟨h₀,⟨es,hl,he,hs⟩,f,hd,hf,hfin,hn,hu hg⟩

end Septic.CurveIndex
