import Septic.PriceSectionJumps
import Septic.PriceSignedGaps

/-! Записка 58. §7. Относительные лакуны дивизора в одной точке и их нижняя оценка. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
variable {v : Valuation D ℤᵐ⁰} {i j : ℕ}

def LocalOrder (f : Valuation D ℤᵐ⁰ → ℤ) (w : Point k D) (t : ℤ) : Prop :=
  ∃ x : D, x ≠ 0 ∧ placeOrder w.val x + f w.val = t ∧
    ∀ v, CurvePlace k v → v ≠ w.val → 0 ≤ placeOrder v x + f v

noncomputable def missingOrders (f : Valuation D ℤᵐ⁰ → ℤ) (w : Point k D) (n : ℕ) :=
  (Icc 1 n).filter fun j : ℕ => ¬ LocalOrder f w (-(j:ℤ))

theorem count_orders [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hd : Degree k f m) (hb : b ∈ divisorSpace k f) (hn : b ≠ 0)
    (ht : ∀ i, IsGap k w.val i → i ≤ n)
    {A B : Finset ℕ} (ha : ∀ i ∈ A, LocalOrder f w (i:ℤ))
    (hB : B ⊆ Icc 1 n) (hu : ∀ j ∈ B, LocalOrder f w (-(j:ℤ))) :
    A.card + B.card + gapGenus k D ≤ m + n + 1 := by
  let t : ↥A ⊕ ↥B → ℤ := Sum.elim (fun i => (i.val:ℤ)) (fun j => -(j.val:ℤ))
  have hj (j : B) : 1 ≤ j.val ∧ j.val ≤ n := mem_Icc.mp (hB j.property)
  have he (r) : LocalOrder f w (t r) := by
    rcases r with i|j
    · exact ha _ i.property
    exact hu _ j.property
  choose x hx hd' hm using he
  have hi : Function.Injective t := by
    rintro (i|j) (l|p) h₀
    · exact congrArg Sum.inl (Subtype.ext (Int.ofNat_inj.mp h₀))
    · change (i.val : ℤ) = -(p.val:ℤ) at h₀
      have := hj p;omega
    · change -(j.val : ℤ) = (l.val:ℤ) at h₀
      have := hj j;omega
    change -(j.val : ℤ) = -(p.val:ℤ) at h₀
    exact congrArg Sum.inr (Subtype.ext (by omega))
  have hi' : Function.Injective fun i => placeOrder w.val (x i) := by
    intro i j hh
    exact hi ((hd' i).symm.trans ((congrArg (· + f w.val) hh).trans (hd' j)))
  have hw (r) : -(n:ℤ) ≤ placeOrder w.val (x r) + f w.val := by
    rw [hd']
    rcases r with i|j
    · change -(n:ℤ) ≤ (i.val:ℤ);omega
    change -(n:ℤ) ≤ -(j.val:ℤ)
    have := hj j;omega
  have hh := signed_gaps h hd hb hn ht hx hi' hw hm
  rwa [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at hh

theorem missing_lower [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hb : b ∈ divisorSpace k f) (hn : b ≠ 0)
    (ht : ∀ i, IsGap k w.val i → i ≤ n) :
    (jumps (divisorSpace k f) f w m).card + gapGenus k D ≤
      m + 1 + (missingOrders f w n).card := by
  let B := Icc 1 n \ missingOrders f w n
  have ha (i) (hi : i ∈ jumps (divisorSpace k f) f w m) : LocalOrder f w (i:ℤ) := by
    obtain ⟨x,hx,h₀,he⟩ := (mem_filter.mp hi).2
    exact ⟨x,h₀,he,fun v hv _ => (mem_series h₀).mp hx ⟨v,hv⟩⟩
  have hu (j) (hj : j ∈ B) : LocalOrder f w (-(j:ℤ)) :=
    of_not_not fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  have hh := count_orders h hd hb hn ht ha (show B ⊆ Icc 1 n from fun _ hj => (mem_sdiff.mp hj).1) hu
  have hc : (Icc 1 n).card ≤ B.card + (missingOrders f w n).card := card_le_card_sdiff_add_card
  rw [Nat.card_Icc] at hc
  omega

end Septic.Price
