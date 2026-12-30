import Septic.TorusCentral
import Mathlib.GroupTheory.Perm.Basic

/-! Записка 57. §4. Инвариантное паросочетание, покрывающее все точки с точностью до одной. -/
namespace Septic.Torus
open Equiv
open scoped Classical
variable {G α : Type} [Group G] [Finite α]

def matched (π : G →* Perm α) (a : α → α) : Prop :=
  Function.Involutive a ∧ (∀ g i, a (π g i) = π g (a i)) ∧
  ∀ i j, a i = i → a j = j → i = j

omit [Finite α] in
theorem fill_fixed (π : G →* Perm α) (a : Perm α)
    (ha : ∀ i, a (a i) = i) (hc : ∀ g i, a (π g i) = π g (a i))
    (hf : ∀ ρ : G →* Perm {i // a i = i}, ∃ b, matched ρ b) :
    ∃ b, matched π b := by
  let T := {i // a i = i}
  have hh (g : G) (i : α) : a (π g i) = π g i ↔ a i = i := by
    rw [hc,(π g).injective.eq_iff]
  let ρ : G →* Perm T := {
    toFun := fun g => (π g).subtypePerm (p:=fun i => a i = i) (hh g)
    map_one' := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      change π 1 i.val = i.val
      rw [map_one];rfl
    map_mul' := by
      intro g h
      apply Equiv.ext
      intro i
      apply Subtype.ext
      change π (g*h) i.val = π g (π h i.val)
      rw [map_mul];rfl }
  obtain ⟨b,hb,hg,hu⟩ := hf ρ
  let c (i : α) : α := if h : a i = i then (b ⟨i,h⟩).val else a i
  have he (i : T) : c i.val = (b i).val := dif_pos i.property
  have hd (i : α) (h : a i ≠ i) : c i = a i := dif_neg h
  have ht (i : α) (h : c i = i) : a i = i := by
    by_contra hn
    exact hn ((hd i hn).symm.trans h)
  refine ⟨c,?_,?_,?_⟩
  · intro i
    by_cases h : a i = i
    · let j : T := ⟨i,h⟩
      change c (c j.val) = j.val
      rw [he,he,hb]
    rw [hd i h,hd (a i) (a.injective.ne h),ha]
  · intro g i
    by_cases h : a i = i
    · let j : T := ⟨i,h⟩
      change c (ρ g j).val = π g (c j.val)
      rw [he,hg,he]
      rfl
    rw [hd i h,hd _ (mt (hh g _).mp h),hc]
  intro i j hi hj
  let x : T := ⟨i,ht i hi⟩
  let y : T := ⟨j,ht j hj⟩
  exact congrArg Subtype.val (hu x y (Subtype.ext ((he x).symm.trans hi))
    (Subtype.ext ((he y).symm.trans hj)))

theorem matching {α : Type} [Finite α] (hG : IsPGroup 2 G) (π : G →* Perm α) : ∃ a, matched π a := by
  rcases subsingleton_or_nontrivial α with h|h
  · exact ⟨id,fun _ => rfl,fun _ _ => rfl,fun i j _ _ => h.elim i j⟩
  obtain ⟨a,hn,ha,hc⟩ := central_permutation hG π
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp hn
  have ht : Nat.card {i // a i = i} < Nat.card α := Finite.card_subtype_lt (x:=i) hi
  exact fill_fixed π a ha hc (fun ρ => matching hG ρ)
termination_by Nat.card α

end Septic.Torus
