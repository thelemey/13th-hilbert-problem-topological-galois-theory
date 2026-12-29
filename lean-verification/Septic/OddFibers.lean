import Septic.ReduceBalanced
import Septic.FourConstants
import Septic.BothEstimates

/-! Записка 51. Формула (5) для четвёрки с согласованной чётностью на семи листах. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}

def Varies (k : Type) [Field k] [Algebra k F] (S : Finset (Option F)) : Prop :=
  ¬ ∀ z ∈ S, ∃ a : F, z = some a ∧ IsAlgebraic k a

def OddAt (x : M) (S : Finset (Option F)) (v : Valuation M ℤᵐ⁰) : Prop :=
  ∃ a ∈ S, ¬ 2 ∣ mult x a v

def SameParity (X : Label → M) (S : Finset (Option F)) : Prop :=
  ∀ v, CurvePlace F v → ∀ i j, OddAt (X i) S v → OddAt (X j) S v

def Located (X : Label → M) (i : Label) (S : Finset (Option F)) : Prop :=
  (↑S ⊆ evenValues F (X i) ∪ poleImages F X i) ∧
  (¬ ({some 0,none} : Finset (Option F)) ⊆ S → ↑S ⊆ evenValues F (X i))

theorem odd_positive {m : ℕ} (hm : ¬ 2 ∣ m) : 0 < m :=
  Nat.pos_of_ne_zero (fun he => hm (he.symm ▸ dvd_zero 2))

theorem odd_pole [CharZero F] (hv : CurvePlace F v)
    (hx : ∀ i, Transcendental F (X i)) (h : Hamilton X) (hp : ∏ i, X i = -1)
    (hs : S.card ≤ 4) (ht : Varies k S) (ho : ∀ i, OddAt (X i) S v) :
    (∃ i, 1 < v (X i)) ∧ ({some 0,none} : Finset (Option F)) ⊆ S := by
  let w : Pic.Place F M := ⟨v,hv⟩
  have hh : ∃ i, 1 < v (X i) := by
    by_contra! hi
    have hu (i) : ∃ a, some a ∈ S ∧ Pic.Value w (X i) a := by
      obtain ⟨a,ha,hm⟩ := ho i
      cases a with
      | none => exact ((hi i).not_gt (at_infinity.mp (odd_positive hm))).elim
      | some a => exact ⟨a,ha,(at_finite (hx i) a).mp (odd_positive hm)⟩
    choose Y hy he using hu
    obtain ⟨h₁,h₂⟩ := reduce_balanced h hp he
    exact ht (four_rigid h₁ h₂ hs hy k)
  refine ⟨hh,?_⟩
  obtain ⟨i,hi⟩ := hh
  obtain ⟨j,hj⟩ := zero_with_pole hp hi
  have he : Pic.Value w (X j) 0 := Pic.value_iff.mpr (by simpa [w] using hj)
  have hu (l) (z : Option F) (hz : 0 < mult (X l) z v) : z ∈ S := by
    obtain ⟨a,ha,hm⟩ := ho l
    exact mult_unique hv (hx l) (odd_positive hm) hz ▸ ha
  exact insert_subset (hu j _ ((at_finite (w:=w) (hx j) _).mpr he))
    (singleton_subset_iff.mpr (hu i _ (at_infinity.mpr hi)))

theorem locate [CharZero F] (hx : ∀ i, Transcendental F (X i))
    (h : Hamilton X) (hp : ∏ i, X i = -1) (hs : S.card ≤ 4)
    (ht : Varies k S) (ho : SameParity X S) (i : Label) : Located X i S := by
  have he (a) (ha : a ∈ S) (hn : a ∉ evenValues F (X i)) :
      a ∈ poleImages F X i ∧ ({some 0,none} : Finset (Option F)) ⊆ S := by
    change ¬ ∀ v, CurvePlace F v → 2 ∣ mult (X i) a v at hn
    push_neg at hn
    obtain ⟨v,hv,hm⟩ := hn
    obtain ⟨hh,hu⟩ := odd_pole hv hx h hp hs ht (fun j => ho v hv i j ⟨a,ha,hm⟩)
    exact ⟨⟨v,hv,odd_positive hm,hh⟩,hu⟩
  exact ⟨fun a ha => or_iff_not_imp_left.mpr fun hn => (he a ha hn).1,
    fun hn a ha => Classical.byContradiction fun hh => hn (he a ha hh).2⟩

end Septic.Parameters
