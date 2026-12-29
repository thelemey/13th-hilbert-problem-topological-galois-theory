import Septic.Simple

/-! Записка 53. Вклад действия инерции на конечном множестве через stabilizer и неподвижные точки. -/
namespace Septic.Threshold
open Finset MulAction
open scoped Classical
variable {G : Type} [Group G] [Fintype G] (Y : Type) [Fintype Y] [MulAction G Y]

noncomputable def moves (I : Subgroup G) : Finset G :=
  (univ.filter (fun g => g ∈ I)).erase 1

theorem mem_moves {g : G} {I : Subgroup G} : g ∈ moves I ↔ g ≠ 1 ∧ g ∈ I := by
  simp [moves]

noncomputable def mark (g : G) : ℤ :=
  ((univ.filter fun y : Y => g • y = y).card : ℤ)

noncomputable def cost (I : Subgroup G) : ℤ := ∑ g ∈ moves I, mark Y g

theorem cost_nonneg (I : Subgroup G) : 0 ≤ cost Y I :=
  sum_nonneg fun _ _ => Int.natCast_nonneg _

theorem count_meet (I H : Subgroup G) :
    (∑ g ∈ moves I, if g ∈ H then (1:ℤ) else 0) = (Nat.card ↥(I ⊓ H) : ℤ) - 1 := by
  let R := univ.filter (fun g => g ∈ I ⊓ H)
  have he : (moves I).filter (fun g => g ∈ H) = R.erase 1 := by
    ext x
    simp [mem_moves,R,and_assoc]
  have hc : Nat.card ↥(I ⊓ H) = R.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hm : 1 ∈ R := mem_filter.mpr ⟨mem_univ _,(I ⊓ H).one_mem⟩
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,hc,card_erase_of_mem hm,
    Nat.cast_sub (card_pos.mpr ⟨1,hm⟩),Nat.cast_one]

theorem cost_eq (I : Subgroup G) :
    cost Y I = ∑ y : Y, ((Nat.card ↥(I ⊓ stabilizer G y):ℤ) - 1) := by
  simp_rw [← count_meet]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp [mark,mem_stabilizer_iff]

end Septic.Threshold
