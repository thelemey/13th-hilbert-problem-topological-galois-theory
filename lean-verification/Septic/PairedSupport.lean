import Septic.BranchSupport
import Septic.FrameDifference

/-! Записка 51. Неупорядоченная пара прообразов и действие матрицы перехода. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}

noncomputable def duo (B : Frame F) (t : F) : Finset (Option F) :=
  {pre B t,pre B (-t)}

noncomputable def pairing (B : Frame F) (s : F) : Finset (Finset (Option F)) :=
  {duo B 1,duo B s}

theorem duo_union (B : Frame F) (s : F) : duo B 1 ∪ duo B s = supportFour B s := by
  ext
  simp only [duo,supportFour,mem_union,mem_insert,mem_singleton,or_assoc]

theorem RegularFour.disjoint (hs : RegularFour s) (B : Frame F) :
    Disjoint (duo B 1) (duo B s) := by
  have hh (t u : F) : pre B t = pre B u ↔ t = u := (pre_injective B).eq_iff
  have h₁ : (1:F) ≠ -s := fun hu => hs.neg (by linear_combination hu)
  have h₂ : (-1:F) ≠ -s := fun hu => hs.ne (by linear_combination hu)
  rw [disjoint_left]
  intro z ha hb
  simp only [duo,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> simp only [hh] at hb
  · exact hb.elim hs.ne.symm h₁
  exact hb.elim hs.neg.symm h₂

theorem duo_card [CharZero F] (B : Frame F) (ht : t ≠ 0) : (duo B t).card = 2 := by
  have he : t ≠ -t := fun h' => ht (by
    have hu : 2*t = 0 := by linear_combination h'
    exact (mul_eq_zero.mp hu).resolve_left two_ne_zero)
  exact card_eq_two.mpr ⟨_,_,(pre_injective B).ne he,rfl⟩

theorem pre_transition (he : pre B t = pre G u) :
    let T := transition G B
    (T.c*t+T.e)*u = T.a*t+T.b := by
  have hh : slope B t*offset G u - offset B t*slope G u = 0 :=
    Classical.byContradiction fun hn => distinct_roots hn he
  unfold slope offset at hh
  simp only [transition]
  linear_combination -hh

theorem pair_exchange {α : Type} [DecidableEq α] {a b c e : α}
    (he : ({a,b} : Finset α) = {c,e}) : (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  have h (z) : (z = a ∨ z = b) ↔ z = c ∨ z = e := by
    simpa only [mem_insert,mem_singleton] using (show z ∈ ({a,b} : Finset α) ↔ z ∈ ({c,e} : Finset α) by rw [he])
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h e
  grind

theorem duo_odd [CharZero F] (he : duo B t = duo G u) :
    let T := transition G B
    T.a*T.c*t^2 = T.b*T.e := by
  have hh (v : F) (h : pre B t = pre G v) (h' : pre B (-t) = pre G (-v)) :
      let T := transition G B
      T.a*T.c*t^2 = T.b*T.e := by
    let T := transition G B
    have h₁ : (T.c*t+T.e)*v = T.a*t+T.b := pre_transition h
    have h₂ : (T.c*(-t)+T.e)*(-v) = T.a*(-t)+T.b := pre_transition h'
    intro R
    change T.a*T.c*t^2 = T.b*T.e
    have hz : 2*(T.a*T.c*t^2-T.b*T.e) = 0 := by
      linear_combination (T.c*(-t)+T.e)*h₁ + (T.c*t+T.e)*h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
  unfold duo at he
  rcases pair_exchange he with ⟨h,h'⟩|⟨h,h'⟩
  · exact hh u h h'
  exact hh (-u) h (by rwa [neg_neg])

end Septic.Parameters
