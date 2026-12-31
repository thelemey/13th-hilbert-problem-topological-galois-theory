import Septic.CurveIndexArcTail

/-! Записка 04. §2, лемма 3. После дополнения кубикой обращаются в нуль три степенные суммы. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S] {q : Fin 4 → R}
    {w : Fin 3 → R} {f : R →+* R} {π : Equiv.Perm (Fin 4)} {τ : Equiv.Perm (Fin 3)}

def arcMoments (y : Fin 7 → R) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∑ i, y i ^ n = 0

theorem arcMoments_of_tail [IsDomain R] [CharZero R] (hi : Function.Injective w)
    (ht : ∀ i, tailEquation q (w i) = 0) : arcMoments (Fin.append q w) := by
  obtain ⟨ha,hb,hd⟩ := arc_vieta (ht 0) (ht 1) (ht 2)
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have hs : ∑ i, w i ^ 2 = (-headA q)^2 - 2*headB q := by
    rw [← ha,← hb]
    simp [Fin.sum_univ_succ]
    ring
  have hc : ∑ i, w i ^ 3 = (-headA q)^3 - 3*(-headA q)*headB q + 3*(-headD q) := by
    rw [← ha,← hb,← hd]
    simp [Fin.sum_univ_succ]
    ring
  intro n hn hm
  rw [Fin.sum_univ_add (a:=4) (b:=3)]
  simp only [Fin.append_left,Fin.append_right]
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl|rfl|rfl
  · have hh : ∑ i, w i = -headA q := by simpa [Fin.sum_univ_succ,add_assoc] using ha
    simp only [pow_one,hh]
    exact add_neg_cancel (headA q)
  · rw [hs]
    linear_combination -(headB_eq q)
  rw [hc]
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  linear_combination 3 * headA q * headB_eq q - headD_eq q

end Septic.CurveIndex
