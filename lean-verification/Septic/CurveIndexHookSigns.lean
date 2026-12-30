import Septic.CurveIndexHookWeight

/-! Записка 04. §6. Два противоположных знака на соседних транспозициях блоков. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}

theorem hook_steps : ∀ i : Fin 6, i.val ≠ 3 →
    (atZ hook (i.val+1) - atZ hook i.val = if i.val < 3 then 1 else -1) ∧
    ∀ j : Fin 6, j.val < i.val →
      atZ hook (i.val+1) ≠ atZ hook j.val + 1 ∧ atZ hook (i.val+1) ≠ atZ hook j.val - 1 := by
  decide +kernel

variable [CharZero k]

theorem hook_block (h : Chain s 7) (hr : Realized s) (hp : Occurs s 7 hook) :
    ∃ v, v ≠ 0 ∧ (∀ i < 3, s i v = v) ∧ (∀ i, 4 ≤ i → i < 6 → s i v = -v) := by
  obtain ⟨v,hv,he⟩ := hp.2
  have hf (i : ℕ) (hi : i < 6) (hi' : i ≠ 3) :
      s i v = if i < 3 then v else -v := by
    obtain ⟨hs,hn⟩ := hook_steps ⟨i,hi⟩ hi'
    change atZ hook (i+1) - atZ hook i = if i < 3 then 1 else -1 at hs
    have hu : ¬ Weight s 7 (exchange (fun j => (atZ hook j:k)) i) := by
      intro ht
      by_cases hz : i = 0
      · subst i
        have hx := ht.zero (by decide)
        change ((1:ℤ):k) = 0 at hx
        exact one_ne_zero (by simpa only [Int.cast_one] using hx)
      obtain ⟨j,hj,hc⟩ := ht.anchor h hr (i:=i-1) (by omega)
      have hl : j < i := by omega
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hc
      simp only [exchange,↓reduceIte,if_neg hl.ne,if_neg (show j ≠ i+1 by omega)] at hc
      obtain ⟨h₁,h₂⟩ := hn ⟨j,by omega⟩ hl
      rcases hc with ha|ha
      · exact h₁ (Int.cast_injective (α:=k) (by rw [Int.cast_add,Int.cast_one];exact ha))
      exact h₂ (Int.cast_injective (α:=k) (by rw [Int.cast_sub,Int.cast_one];exact ha))
    rw [he.fixed h (by omega : i+1 < 7) hu,← Int.cast_sub,hs]
    split <;> simp
  exact ⟨_,hv,fun i hi => (hf i (by omega) (by omega)).trans (if_pos hi),
    fun i hi hl => (hf i hl (by omega)).trans (if_neg (by omega))⟩

end Septic.CurveIndex
