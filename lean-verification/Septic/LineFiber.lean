import Septic.LineMultiplicity

/-! Записка 51. Полный слой как конечное множество мест с суммой кратностей, равной степени. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}

structure CompleteFiber (x : M) (a : Option F) (S : Finset (Valuation M ℤᵐ⁰)) : Prop where
  mem : ∀ v, v ∈ S ↔ CurvePlace F v ∧ 0 < mult x a v
  degree : ∑ v ∈ S, mult x a v = finrank F⟮x⟯ M

theorem fiber_support [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hx : Transcendental F x) (a : Option F) : ∃ S, CompleteFiber x a S := by
  let z := a.getD 0
  let u := algebraMap F M z - x
  obtain ⟨S,hs,hS⟩ := h.support {x,u}
  have hh := hS x (by simp)
  have he := hS u (by simp)
  let T := S.filter fun v => 0 < mult x a v
  refine ⟨T,fun v => ?_,?_⟩
  · unfold T
    rw [mem_filter]
    refine ⟨fun hm => ⟨hs _ hm.1,hm.2⟩,fun hm => ⟨?_,hm.2⟩⟩
    obtain ⟨hv,hm⟩ := hm
    cases a with
    | none => exact hh v hv (order_of_pole _ (at_infinity.mp hm)).ne
    | some b =>
      apply he v hv
      change placeOrder v (algebraMap F M b-x) ≠ 0
      change 0 < (placeOrder v (algebraMap F M b-x)).toNat at hm
      omega
  rw [← h.degree hs hh hx]
  have ht : ∑ v ∈ T, mult x a v = ∑ v ∈ S, mult x a v := by
    refine sum_subset (filter_subset _ _) ?_
    intro v hv hn
    exact Nat.eq_zero_of_not_pos fun hpos => hn (mem_filter.mpr ⟨hv,hpos⟩)
  rw [ht]
  cases a with
  | none => rfl
  | some b =>
    exact fiber_degree (s:=S) (v:=id) (p:=x) (t₀:=algebraMap F M b)
      (fun v hv => (hs v hv).2 _) (h.sum hs he)

theorem CompleteFiber.card_le (h : CompleteFiber x a S) : S.card ≤ finrank F⟮x⟯ M := by
  rw [← h.degree]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
    sum_le_sum (s:=S) (f:=fun _ => 1) (g:=mult x a) (fun v hv => ((h.mem v).mp hv).2)

end Septic.Parameters
