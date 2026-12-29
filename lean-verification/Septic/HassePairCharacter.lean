import Septic.HasseEdgeTrace

/-! Записка 55. §5. Деление на два над целыми числами через подсчёт упорядоченных пар. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

def pairSum (g : Perm Label) := ∑ p : Pair, diagMinor g p.val.1 p.val.2

theorem upper (g : Perm Label) :
    pairSum g = ∑ i, ∑ j, if i < j then diagMinor g i j else 0 := by
  let A (p : Fin 6 × Fin 6) := diagMinor g p.1 p.2
  let S := univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2)
  have he : ∑ p ∈ S, A p = pairSum g :=
    sum_subtype (p:=fun p : Fin 6 × Fin 6 => p.1 < p.2) S (by simp [S]) A
  rw [← he,sum_filter,Fintype.sum_prod_type]

theorem twice_pairSum (g : Perm Label) :
    2 * pairSum g = (Cycles.countFixed g 1 - 1)^2 - Cycles.countFixed g 2 + 1 := by
  rw [← diag_sum,two_mul,upper]
  conv_lhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with ht|rfl|ht
  · rw [if_pos ht,if_neg ht.not_gt,add_zero]
  · simp [diagMinor]
  rw [if_pos ht,if_neg ht.not_gt,zero_add,diagMinor,diagMinor,mul_comm (rep g j j),
    mul_comm (rep g j i)]

theorem pair_formula (g : Perm Label) : Cycles.pairCharacter g = pairSum g := by
  rw [Cycles.pairCharacter,← twice_pairSum]
  omega

theorem numerator_even (g : Perm Label) :
    2 * Cycles.pairCharacter g = (Cycles.countFixed g 1 - 1)^2 - Cycles.countFixed g 2 + 1 := by
  rw [pair_formula,twice_pairSum]


end Wedges

end Septic.HasseWitt
