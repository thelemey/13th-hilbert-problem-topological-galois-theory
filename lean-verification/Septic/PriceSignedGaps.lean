import Septic.PriceSectionZeros
import Septic.FunctionGenus

/-! Записка 58. §7. Оценка числа различных порядков при разрешении добавочного полюса. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
variable {v : Valuation D ℤᵐ⁰} {i j : ℕ}

variable {ι : Type} [Fintype ι] {x : ι → D} [CharZero D] [IsAlgClosed k]

theorem signed_gaps (h : CurveField k D) (hd : Degree k f m)
    (hb : b ∈ divisorSpace k f) (hn : b ≠ 0)
    (ht : ∀ i, IsGap k w.val i → i ≤ n)
    (hx : ∀ i, x i ≠ 0) (hi : Function.Injective fun i => placeOrder w.val (x i))
    (hw : ∀ i, -(n:ℤ) ≤ placeOrder w.val (x i) + f w.val)
    (hu : ∀ i, ∀ v, CurvePlace k v → v ≠ w.val → 0 ≤ placeOrder v (x i) + f v) :
    Fintype.card ι + gapGenus k D ≤ m + n + 1 := by
  obtain ⟨T,hT,he⟩ := hd
  obtain ⟨R,hR,hr⟩ := h.support {b}
  let S := insert w.val (T ∪ R)
  have hs : w.val ∈ S := mem_insert_self _ _
  have hv (v) (hh : v ∈ S) : CurvePlace k v := by
    rcases mem_insert.mp hh with rfl|hm
    · exact w.property
    exact (mem_union.mp hm).elim (hT.valid v) (hR v)
  have hc : Pic.Support k f S := ⟨hv,fun v hh =>
    mem_insert_of_mem (mem_union_left _ (hT.cover _ hh))⟩
  have ht' : Supported k S b :=
    fun v hv hh => mem_insert_of_mem (mem_union_right _ (hr b (by simp) v hv hh))
  let B (v : Valuation D ℤᵐ⁰) := (placeOrder v b + f v).toNat
  have he' : ∑ v ∈ S, B v = m := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    have heq (v) (hh : v ∈ S) : (B v : ℤ) = placeOrder v b + f v :=
      Int.toNat_of_nonneg ((mem_series hn).mp hb ⟨v,hv v hh⟩)
    rw [sum_congr rfl heq,sum_add_distrib,h.sum hv ht',hc.sum hT,zero_add,he]
  let A (v : Valuation D ℤᵐ⁰) := B v + if v = w.val then n else 0
  have ha : ∑ v ∈ S, A v = m+n := by simp [A,sum_add_distrib,he',hs]
  have hz (v) (hh : CurvePlace k v) (hm : v ∉ S) : A v = 0 := by
    have h₀ := not_ne_iff.mp (mt (ht' _ hh) hm)
    have h₁ := not_ne_iff.mp (mt (hc.cover _) hm)
    have h₂ : v ≠ w.val := fun he => hm (he.symm ▸ hs)
    simp [A,B,h₀,h₁,h₂]
  let u (i : ι) := x i / b
  have hi' : LinearIndependent k u := by
    apply independent_orders w.property (fun i => div_ne_zero (hx i) hn)
    intro i j hh
    apply hi
    change placeOrder w.val (x i / b) = placeOrder w.val (x j / b) at hh
    rw [order_div _ (hx i) hn,order_div _ (hx j) hn] at hh
    change placeOrder w.val (x i) = placeOrder w.val (x j)
    omega
  have hp (v) (hh : CurvePlace k v) (i) : poleOrder v (u i) ≤ A v := by
    unfold poleOrder u A B
    rw [order_div _ (hx i) hn]
    split
    · subst v;have := hw i;omega
    · rename_i hne;have := hu i v hh hne;omega
  let L := (h.finite_gaps w.property).toFinset
  have hl (i) (hm : i ∈ L) : IsGap k w.val i ∧ i ≤ A w.val := by
    have hg : IsGap k w.val i := (h.finite_gaps w.property).mem_toFinset.mp hm
    exact ⟨hg,(ht i hg).trans (by simp [A])⟩
  have hh := h.gap_dimension w.property hs hl hz hi' hp
  rw [ha] at hh
  rw [h.genus_eq w.property,Set.ncard_eq_toFinset_card _ (h.finite_gaps w.property)]
  exact hh

end Septic.Price
