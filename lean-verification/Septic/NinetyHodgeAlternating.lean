import Septic.NinetyHodgeTable

/-! Записка 52. §4. Продолжение равенства знакопеременных коэффициентов с возрастающих троек. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

def read (s : k) (v : Pair) : k := (v.1 : k) + v.2 * s
def coeff (s : k) (i : Row) (a b c : Label) : k := read s (raw i a b c) / 14

def Alt (f : Label → Label → Label → k) : Prop :=
  (∀ a b c, f b a c = -f a b c) ∧ ∀ a b c, f a c b = -f a b c

theorem read_neg (s : k) (v : Pair) : read s (-v) = -read s v := by
  simp only [read,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
  ring

theorem coeff_alt (s : k) (i : Row) : Alt (coeff s i) := by
  constructor
  · intro a b c
    simp only [coeff,raw,code_first a b c,fetch_neg,read_neg,neg_div]
  intro a b c
  simp only [coeff,raw,code_last a b c,fetch_neg,read_neg,neg_div]

variable {f g : Label → Label → Label → k}

theorem Alt.permute (h : Alt f) (p : Perm Label) : Alt (fun a b c => f (p a) (p b) (p c)) :=
  ⟨fun _ _ _ => h.1 _ _ _,fun _ _ _ => h.2 _ _ _⟩

theorem alt_sum (v : Row → k) (s : k) : Alt (fun a b c => ∑ i, v i * coeff s i a b c) := by
  constructor
  · intro a b c
    simp only [fun i => (coeff_alt s i).1 a b c,mul_neg,sum_neg_distrib]
  intro a b c
  simp only [fun i => (coeff_alt s i).2 a b c,mul_neg,sum_neg_distrib]

theorem alt_zero [CharZero k] {x : k} (h : x = -x) : x = 0 := by
  have hh : (2 : k)*x = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem Alt.compare [CharZero k] (hf : Alt f) (hg : Alt g)
    (he : ∀ a b c, a < b → b < c → f a b c = g a b c) :
    ∀ a b c, f a b c = g a b c := by
  have h₁ (a b c : Label) (h : a ≤ c) (h' : b ≤ c) : f a b c = g a b c := by
    rcases lt_trichotomy a b with ha|hab|ha
    · rcases h'.eq_or_lt with hbc|hb
      · subst c
        rw [alt_zero (hf.2 a b b),alt_zero (hg.2 a b b)]
      exact he _ _ _ ha hb
    · subst b
      rw [alt_zero (hf.1 a a c),alt_zero (hg.1 a a c)]
    rw [hf.1 b a c,hg.1 b a c]
    rcases h.eq_or_lt with hac|hb
    · subst c
      rw [alt_zero (hf.2 b a a),alt_zero (hg.2 b a a)]
    rw [he _ _ _ ha hb]
  intro a b c
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact h₁ a b c (hab.trans hbc) hbc
    rw [hf.2 a c b,hg.2 a c b,h₁ a c b hab (le_of_not_ge hbc)]
  by_cases hac : a ≤ c
  · exact h₁ a b c hac ((le_of_not_ge hab).trans hac)
  rw [hf.1 b a c,hg.1 b a c,hf.2 b c a,hg.2 b c a,
    h₁ b c a (le_of_not_ge hab) (le_of_not_ge hac)]

end Hodge

end Septic.Ninety
