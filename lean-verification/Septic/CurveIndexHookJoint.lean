import Septic.CurveIndexManySwaps

/-! Записка 04. §6. Выделение вектора со знаками блоков и линейным соотношением. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}
open Equiv.Perm
variable {ρ : Perm (Fin 7) →* Module.End k V} {v : V}

theorem hook_adjacent [CharZero k] (h : Chain s 7) (hr : Realized s)
    (he : Joint s 7 (fun i => (atZ hook i:k)) v) :
    (∀ i < 3, s i v = v) ∧ (∀ i, 4 ≤ i → i < 6 → s i v = -v) := by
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
  exact ⟨fun i hi => (hf i (by omega) (by omega)).trans (if_pos hi),
    fun i hi hl => (hf i hl (by omega)).trans (if_neg (by omega))⟩

theorem fourth_operator (ρ : Perm (Fin 7) →* Module.End k V) :
    X (fun i => ρ (adj i)) 4 =
      ρ (swap 0 4) + ρ (swap 1 4) + ρ (swap 2 4) + ρ (swap 3 4) := by
  simp only [X,mul_add,add_mul,mul_zero,zero_mul,zero_add,← map_mul]
  have h₀ : adj 3 * (adj 2 * (adj 1 * adj 0 * adj 1) * adj 2) * adj 3 = swap 0 4 := by decide
  have h₁ : adj 3 * (adj 2 * adj 1 * adj 2) * adj 3 = swap 1 4 := by decide
  have h₂ : adj 3 * adj 2 * adj 3 = swap 2 4 := by decide
  rw [h₀,h₁,h₂]
  rfl

structure HookVector (ρ : Perm (Fin 7) →* Module.End k V) (v : V) : Prop where
  left : ∀ i < 3, ρ (adj i) v = v
  right : ∀ i, 4 ≤ i → i < 6 → ρ (adj i) v = -v
  boundary : ρ (swap 0 4) v + ρ (swap 1 4) v + ρ (swap 2 4) v + ρ (swap 3 4) v = -v

theorem hook_vector [CharZero k] (hp : Occurs (fun i => ρ (adj i)) 7 hook) :
    ∃ v, v ≠ 0 ∧ HookVector ρ v := by
  obtain ⟨v,hv,he⟩ := hp.2
  have hr : Realized (fun i => ρ (adj i)) :=
    ⟨Perm (Fin 7),inferInstance,inferInstance,ρ,fun i => ⟨adj i,rfl⟩⟩
  obtain ⟨hl,hh⟩ := hook_adjacent (adj_chain ρ) hr he
  refine ⟨v,hv,hl,hh,?_⟩
  have hu := he 4 (by decide)
  simp only [fourth_operator,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply,
    show atZ hook 4 = -1 from rfl,Int.cast_neg,Int.cast_one,neg_one_smul] at hu
  exact hu

end Septic.CurveIndex
