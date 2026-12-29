import Septic.ThresholdFanoFixed

/-! Записка 53. Перенос шести неподвижных разметок сопряжением в S₇. -/
namespace Septic.Threshold
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
namespace Fano

theorem twice {g : Perm Label} {p : ℕ} (hp : Nat.Prime p)
    (ho : orderOf g = p) (hc : g.support.card = 2*p) :
    g.cycleType = p ::ₘ {p} := by
  obtain ⟨n,hn⟩ := cycleType_prime_order (σ:=g) (ho.symm ▸ hp)
  rw [ho] at hn
  rw [← sum_cycleType,hn,Multiset.sum_replicate,smul_eq_mul] at hc
  have he := Nat.eq_of_mul_eq_mul_right hp.pos hc
  rw [hn,he]
  rfl

theorem type_two : g2.cycleType = 2 ::ₘ {2} := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply twice (by decide) _ (by decide)
  apply orderOf_eq_prime
  · exact Equiv.ext (show ∀ i, g2 (g2 i) = i by decide)
  · exact fun h => (show g2 3 ≠ 3 by decide) (congrArg (fun p : Perm Label => p 3) h)

theorem type_three : g3.cycleType = 3 ::ₘ {3} := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply twice (by decide) _ (by decide)
  apply orderOf_eq_prime
  · exact Equiv.ext (show ∀ i, g3 (g3 (g3 i)) = i by decide)
  · exact fun h => (show g3 1 ≠ 1 by decide) (congrArg (fun p : Perm Label => p 1) h)

theorem move_fixed {p q : Perm Label} (hc : p.cycleType = q.cycleType)
    (hp : ∃ f : Fin 6 → Planes, Function.Injective f ∧ ∀ i, p • f i = f i) :
    ∃ f : Fin 6 → Planes, Function.Injective f ∧ ∀ i, q • f i = f i := by
  obtain ⟨f,hi,hf⟩ := hp
  obtain ⟨σ,rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr hc)
  refine ⟨fun i => σ • f i,fun i j he => hi ((MulAction.injective σ) he),fun i => ?_⟩
  rw [mul_smul,mul_smul,inv_smul_smul,hf]

theorem mark_ge {G Y : Type} [Group G] [Fintype Y] [MulAction G Y] (g : G) (f : Fin 6 → Y)
    (hi : Function.Injective f) (hf : ∀ i, g • f i = f i) : 6 ≤ mark Y g := by
  have hc := card_le_card_of_injOn f
    (show Set.MapsTo f (univ : Finset (Fin 6)) (↑(univ.filter fun y : Y => g • y = y) : Set Y)
      from fun i _ => mem_filter.mpr ⟨mem_univ _,hf i⟩) hi.injOn
  rw [card_univ,Fintype.card_fin] at hc
  exact Int.ofNat_le.mpr hc

theorem six (g : A7) (h : g.val.cycleType = 2 ::ₘ {2} ∨ g.val.cycleType = 3 ::ₘ {3}) :
    6 ≤ mark Planes g := by
  have he : ∃ f : Fin 6 → Planes, Function.Injective f ∧ ∀ i, g.val • f i = f i := by
    rcases h with h | h
    · exact move_fixed (type_two.trans h.symm) fixed_two
    · exact move_fixed (type_three.trans h.symm) fixed_three
  obtain ⟨f,hi,hf⟩ := he
  exact mark_ge g f hi hf

end Fano

end Septic.Threshold
