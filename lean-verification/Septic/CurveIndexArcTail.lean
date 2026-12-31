import Septic.CurveIndexArcUnique
import Mathlib.Algebra.BigOperators.Fin

/-! Записка 04. §2, лемма 3. Кубика, восстанавливающая три недостающих корня по четырём первым. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S] {q : Fin 4 → R}
    {w : Fin 3 → R} {f : R →+* R} {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)}

def headA (q : Fin 4 → R) : R := ∑ i, q i

def headPair (q : Fin 4 → R) : R :=
  (q 0+q 1)*(q 2+q 3) + q 0*q 1 + q 2*q 3

def headB (q : Fin 4 → R) : R := headA q ^ 2 - headPair q

def headD (q : Fin 4 → R) : R :=
  headA q * (headB q - headPair q) + q 0*q 1*(q 2+q 3) + q 2*q 3*(q 0+q 1)

def tailEquation (q : Fin 4 → R) (z : R) : R :=
  auxCubic (headA q) (headB q) (headD q) z

theorem headB_eq (q : Fin 4 → R) : 2 * headB q = headA q ^ 2 + ∑ i, q i ^ 2 := by
  simp [headB,headA,headPair,Fin.sum_univ_succ]
  ring

theorem headD_eq (q : Fin 4 → R) :
    6 * headD q = headA q ^ 3 + 3*headA q*(∑ i, q i ^ 2) + 2*(∑ i, q i ^ 3) := by
  simp [headD,headB,headA,headPair,Fin.sum_univ_succ]
  ring

theorem head_map (g : R →+* S) (q : Fin 4 → R) :
    g (headA q) = headA (g ∘ q) ∧ g (headB q) = headB (g ∘ q) ∧
      g (headD q) = headD (g ∘ q) := by
  simp [headD,headB,headA,headPair,map_sum]

end Septic.CurveIndex
