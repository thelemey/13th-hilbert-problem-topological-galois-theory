import Septic.TorusSmall
import Septic.TorusInitial

/-! Записка 57. §2. Место произвольного расширения с попарно различными значениями всех мономов. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x y : Fin n → Ω} {a b : Ω}

open MvPolynomial MonomialOrder IsLocalRing

theorem reduces_zero_iff : Reduces V a 0 ↔ V.valuation a < 1 := by
  constructor
  · rintro ⟨u,rfl,hu⟩
    exact (V.valuation_lt_one_iff u).mp ((residue_eq_zero_iff u).mp hu)
  intro h
  let u : V := ⟨a,V.mem_of_valuation_le_one a h.le⟩
  exact ⟨u,rfl,(residue_eq_zero_iff u).mpr ((V.valuation_lt_one_iff u).mpr h)⟩

theorem constants_unit {j : k →+* Resid V}
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (j c)) : ConstantUnits k V := by
  intro c hn
  obtain ⟨u,hu,he⟩ := hc c
  rw [← hu]
  exact (V.valuation_eq_one_iff u).mp ((residue_ne_zero_iff_isUnit u).mp
    (by rw [he];exact (map_ne_zero _).mpr hn))

theorem monomial_lt (hx : ∀ i, x i ≠ 0)
    (hr : ∀ a ∈ smallSpace k x, Reduces V a 0) {d e : Fin n →₀ ℕ}
    (h : lex.toSyn d < lex.toSyn e) : powerValue V x d < powerValue V x e := by
  let f (i : Fin n →₀ ℕ) := ∏ j, x j ^ i j
  have he : f e ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)
  have hh (i : Fin n →₀ ℕ) : aeval x (monomial i (1:k)) = f i := by
    rw [aeval_monomial,map_one,one_mul,Finsupp.prod_pow]
  have hs : Small k x (f d / f e) := by
    refine .inr ⟨monomial d 1,monomial e 1,?_,?_,?_⟩
    · intro heq
      apply he
      rw [← hh,heq,map_zero]
    · rw [lex.degree_monomial,lex.degree_monomial,if_neg one_ne_zero,if_neg one_ne_zero]
      exact h
    rw [hh,hh,div_mul_cancel₀ _ he]
  have hm := reduces_zero_iff.mp (hr _ hs)
  rw [map_div₀,div_lt_one₀ (lt_of_le_of_ne zero_le' ((map_ne_zero _).mpr he).symm)] at hm
  exact hm

theorem monomial_place (hi : AlgebraicIndependent k x) :
    ∃ (V : ValuationSubring Ω) (j : k →+* Resid V),
      (∀ c, Reduces V (algebraMap k Ω c) (j c)) ∧ Function.Injective (powerValue V x) := by
  have hx (i) : x i ≠ 0 := by
    intro he
    exact hi.transcendental i (by rw [he];exact isAlgebraic_zero)
  obtain ⟨V,j,hc,hr⟩ := annihilate (smallSpace k x) (fun _ ha _ hb => Small.mul ha hb)
    (one_not_small hi)
  refine ⟨V,j,hc,fun a b he => ?_⟩
  rcases lt_trichotomy (lex.toSyn a) (lex.toSyn b) with h|h|h
  · exact (ne_of_lt (monomial_lt hx hr h) he).elim
  · exact lex.toSyn.injective h
  exact (ne_of_lt (monomial_lt hx hr h) he.symm).elim

end Septic.Torus
