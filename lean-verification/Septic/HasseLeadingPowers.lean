import Septic.HasseGraded
import Septic.HasseRemainder

/-! Записка 55. §5. Переход рекурсии к слою на бесконечности Y⁷+Y=0. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {k : Type} [Field k] {p q : k[X]} {a b : k} {n m i : ℕ}

namespace InfinityChart

def topStep (r : Seven k) : Seven k :=
  ⟨0,r.a+16*r.g,r.b,r.c,r.d,r.e,r.f⟩

def topPowers (k : Type) [Field k] : ℕ → Seven k
  | 0 => ⟨1,0,0,0,0,0,0⟩
  | n+1 => topStep (topPowers k n)

def Matches (p : Seven k[X]) (r : Seven k) (n : ℕ) : Prop :=
  Graded (p.a * X^0) n r.a ∧ Graded (p.b * X^1) n r.b ∧
  Graded (p.c * X^2) n r.c ∧ Graded (p.d * X^3) n r.d ∧
  Graded (p.e * X^4) n r.e ∧ Graded (p.f * X^5) n r.f ∧ Graded (p.g * X^6) n r.g

theorem Matches.step {p : Seven k[X]} {r : Seven k} (h : Matches p r n) :
    Matches (p.step X) (topStep r) (n+1) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h
  have hc' : C (16:k) = 16 := map_ofNat _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Seven.step,topStep,hc',mul_zero,← mul_assoc] using
      (hg.lower (show 0 ≤ 6 by decide)).scale 16
  · change Graded ((p.a+16*p.g*X^6)*X^1) _ _
    rw [add_mul,mul_assoc (16*p.g),← pow_add,mul_assoc]
    simpa only [hc'] using ha.raise.add (hg.raise.scale 16)
  · change Graded ((p.b+16*p.g*X)*X^2) _ _
    rw [add_mul,mul_assoc (16*p.g),← pow_succ',mul_assoc]
    simpa only [hc',mul_zero,add_zero] using hb.raise.add ((hg.lower (show 3 ≤ 6 by decide)).scale 16)
  · change Graded ((p.c+16*p.g*X)*X^3) _ _
    rw [add_mul,mul_assoc (16*p.g),← pow_succ',mul_assoc]
    simpa only [hc',mul_zero,add_zero] using hc.raise.add ((hg.lower (show 4 ≤ 6 by decide)).scale 16)
  · exact hd.raise
  · exact he.raise
  exact hf.raise

theorem leading_powers (n : ℕ) : Matches (powers (X:k[X]) n) (topPowers k n) n := by
  induction n with
  | zero => simp [Matches,powers,topPowers,Graded]
  | succ n ih => exact ih.step

theorem leading_entry (k : Type) [Field k] (i j : ℕ) (hj : j ≤ 6) :
    Graded (entry (X:k[X]) j i * X^j) (17*i) ((topPowers k (17*i)).get j) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := leading_powers (k:=k) (17*i)
  interval_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  exact hg

theorem eval_top [CharP k 17] {y : k} (hy : y^7+y = 0) (n : ℕ) :
    (topPowers k n).eval y = y^n := by
  induction n with
  | zero => simp [topPowers,Seven.eval]
  | succ n ih =>
    rw [topPowers,pow_succ,← ih]
    simp only [topStep,Seven.eval,sixteen]
    linear_combination -(topPowers k n).g * hy

end InfinityChart

end Septic.HasseWitt
