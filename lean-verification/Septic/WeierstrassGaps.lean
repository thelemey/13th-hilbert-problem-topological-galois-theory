import Septic.CurveSupport

/-! Записка 45. Лакуны Вейерштрасса в точке. Для каждой
полярной кратности n строим наименьшие реализуемые числа
во всех классах по модулю n. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}

def SinglePole (F : Type) [Field F] [Algebra F M] (v : Valuation M ℤᵐ⁰)
    (n : ℕ) (x : M) : Prop :=
  x ≠ 0 ∧ placeOrder v x = -(n : ℤ) ∧
  ∀ w, CurvePlace F w → w ≠ v → w x ≤ 1

def IsGap (F : Type) [Field F] [Algebra F M] (v : Valuation M ℤᵐ⁰) (n : ℕ) : Prop :=
  0 < n ∧ ¬ ∃ x, SinglePole F v n x

def GapBound (F : Type) [Field F] [Algebra F M] (v : Valuation M ℤᵐ⁰) (g : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card ≤ g ∧ ∀ n, IsGap F v n → n ∈ T

variable {n g : ℕ}

theorem pole_zero (F : Type) [Field F] [Algebra F M] (v : Valuation M ℤᵐ⁰) :
    SinglePole F v 0 1 :=
  ⟨one_ne_zero,by rw [order_of_unit _ (map_one _),Nat.cast_zero,neg_zero],
    fun w _ _ => (map_one w).le⟩

theorem not_gap (h : ¬ IsGap F v n) : ∃ x, SinglePole F v n x := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1,pole_zero _ _⟩
  exact Classical.byContradiction (fun hh => h ⟨Nat.pos_of_ne_zero hn,hh⟩)

theorem GapBound.some_pole (h : GapBound F v g) : ∃ n : ℕ, 0 < n ∧ ∃ x, SinglePole F v n x := by
  obtain ⟨T,_,ht⟩ := h
  refine ⟨T.sup id + 1,by omega,not_gap (fun hn => ?_)⟩
  have he : T.sup id + 1 ≤ T.sup id := le_sup (f := id) (ht _ hn)
  omega

theorem GapBound.least (h : GapBound F v g) (i : Fin n) :
    ∃ (b : ℕ) (u : M), SinglePole F v (i.val+n*b) u ∧
      ∀ a < b, IsGap F v (i.val+n*a) := by
  classical
  obtain ⟨T,_,ht⟩ := h
  have he : ∃ b, ∃ u, SinglePole F v (i.val+n*b) u := by
    refine ⟨T.sup id + 1,not_gap (fun hn => ?_)⟩
    have hh : i.val+n*(T.sup id+1) ≤ T.sup id := le_sup (f := id) (ht _ hn)
    have hw := Nat.le_mul_of_pos_left (T.sup id+1) (show 0 < n by omega)
    omega
  obtain ⟨u,hu⟩ := Nat.find_spec he
  exact ⟨Nat.find he,u,hu,fun a ha => Classical.byContradiction
    (fun hn => (Nat.find_min he ha) (not_gap hn))⟩

theorem residue_inj (i j : Fin n) (a b : ℕ)
    (he : i.val+n*a = j.val+n*b) : i = j ∧ a = b := by
  have hh := congrArg (· % n) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hh
  have hn : 0 < n := by omega
  exact ⟨Fin.ext hh,Nat.eq_of_mul_eq_mul_left hn (by omega)⟩

end Septic
