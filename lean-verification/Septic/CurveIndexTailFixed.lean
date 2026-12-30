import Septic.CurveIndexHookJoint

/-! Записка 04. §6. Независимость вектора от порядка первых четырёх букв. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}
open Equiv.Perm
variable {ρ : Perm (Fin 7) →* Module.End k V} {v : V}

theorem left_words : ∀ i j : Fin 7, i.val < 4 → j.val < 4 → i ≠ j →
    ∃ r : Fin 6, (List.map adj (leftWord r)).prod = swap i j := by
  decide +kernel

theorem HookVector.first_swap (h : HookVector ρ v) {i j : Fin 7}
    (hi : i.val < 4) (hj : j.val < 4) : ρ (swap i j) v = v := by
  by_cases hh : i = j
  · subst j;rw [show swap i i = 1 from swap_self _,map_one,Module.End.one_apply]
  have ha (l : List ℕ) (hl : ∀ j ∈ l, j < 3) : ρ (l.map adj).prod v = v := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.map_cons,List.prod_cons,map_mul,Module.End.mul_apply,ih hl.2,h.left _ hl.1]
  obtain ⟨r,hr⟩ := left_words i j hi hj hh
  rw [← hr]
  exact ha _ (word_bounds.1 r)

theorem HookVector.fixed_prefix (h : HookVector ρ v) (i : ℕ) (hi : i ≤ 4)
    (g : Perm (Fin 7)) (hg : ∀ j : Fin 7, i ≤ j.val → g j = j) : ρ g v = v := by
  induction i generalizing g with
  | zero =>
    have : g = 1 := Perm.ext (fun j => hg j (Nat.zero_le _))
    rw [this,map_one,Module.End.one_apply]
  | succ i ih =>
    let a : Fin 7 := ⟨i,by omega⟩
    have ha : a.val = i := rfl
    have hb : (g a).val ≤ i := by
      by_contra! hh
      have he := g.injective (hg (g a) hh)
      rw [he] at hh
      omega
    let u := swap a (g a)
    have hu (j : Fin 7) (hj : i ≤ j.val) : (u*g) j = j := by
      rw [Perm.mul_apply]
      by_cases hj' : j = a
      · rw [hj'];exact swap_apply_right _ _
      have hn : i < j.val := by omega
      rw [hg j hn]
      exact swap_apply_of_ne_of_ne hj' (by omega)
    have he := ih (by omega) _ hu
    have hs : ρ u v = v := h.first_swap (by omega) (by omega)
    have ht := congrArg (ρ u) he
    rw [← Module.End.mul_apply,← map_mul,← mul_assoc,show u*u = 1 from swap_mul_self _ _,
      one_mul,hs] at ht
    exact ht

theorem HookVector.same_tail (h : HookVector ρ v) {g r : Perm (Fin 7)}
    (h₄ : g 4 = r 4) (h₅ : g 5 = r 5) (h₆ : g 6 = r 6) : ρ g v = ρ r v := by
  have hr : ρ (r⁻¹*g) v = v := by
    apply h.fixed_prefix 4 le_rfl
    intro i hi
    have he : i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases he with rfl|rfl|rfl <;> simp [h₄,h₅,h₆]
  have hh := congrArg (ρ r) hr
  rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at hh

end Septic.CurveIndex
