import Septic.FrobeniusFixedPairs
import Mathlib.Data.Fintype.Units

/-! Записка 54. §4. Циклы на неупорядоченных парах как орбиты, допускающие обращение порядка. -/
namespace Septic.Frobenius
open Finset Equiv MulAction Subgroup
open scoped Classical
variable {p : Perm Label}

def flipPair (x : Ordered) : Ordered := (Equiv.swap (0:Fin 2) 1).toEmbedding.trans x

theorem flip_involutive (x : Ordered) : flipPair (flipPair x) = x := by
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

theorem flip_comm (p : Perm Label) (x : Ordered) : flipPair (p • x) = p • flipPair x := rfl

def orientPair (u : ℤˣ) (x : Ordered) : Ordered := if u = 1 then x else flipPair x

theorem orient_pair_mul (s t : ℤˣ) (x : Ordered) :
    orientPair (s*t) x = orientPair s (orientPair t x) := by
  rcases Int.units_eq_one_or s with rfl|rfl <;>
    rcases Int.units_eq_one_or t with rfl|rfl <;>
    simp [orientPair,show (-1:ℤˣ) ≠ 1 by decide,flip_involutive]

theorem orient_perm (u : ℤˣ) (p : Perm Label) (x : Ordered) :
    orientPair u (p • x) = p • orientPair u x := by
  unfold orientPair
  split <;> rfl

scoped instance bothActions (p : Perm Label) :
    MulAction (zpowers p × ℤˣ) Ordered where
  smul a x := a.1.val • orientPair a.2 x
  one_smul x := show (1 : Perm Label) • orientPair 1 x = x by simp [orientPair]
  mul_smul a b x := by
    change (a.1.val * b.1.val) • orientPair (a.2*b.2) x =
      a.1.val • orientPair a.2 (b.1.val • orientPair b.2 x)
    rw [orient_pair_mul,orient_perm,mul_smul]

theorem both_plus (a : zpowers p) :
    Fintype.card (fixedBy Ordered (a,(1 : ℤˣ))) = numFix a.val * (numFix a.val - 1) := by
  have he : fixedBy Ordered (a,(1 : ℤˣ)) = fixedBy Ordered a.val := by
    ext x
    change a.val • orientPair 1 x = x ↔ _
    simp [orientPair,mem_fixedBy]
  rw [← fixed_ordered]
  exact Fintype.card_congr (Equiv.setCongr he)

theorem both_minus (a : zpowers p) :
    Fintype.card (fixedBy Ordered (a,(-1 : ℤˣ))) = numFix (a.val^2) - numFix a.val := by
  have he : fixedBy Ordered (a,(-1 : ℤˣ)) = {x | Reversed a.val x} := by
    ext x
    change a.val • orientPair (-1) x = x ↔ Reversed a.val x
    rw [orientPair,if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
    constructor
    · intro h
      exact ⟨DFunLike.congr_fun h 1,DFunLike.congr_fun h 0⟩
    intro h
    apply DFunLike.ext
    intro i
    fin_cases i
    · exact h.2
    · exact h.1
  rw [← fixed_reversed]
  exact Fintype.card_congr (Equiv.setCongr he)

end Septic.Frobenius
