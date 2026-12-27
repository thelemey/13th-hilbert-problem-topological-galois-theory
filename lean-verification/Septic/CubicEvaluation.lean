import Septic.CubicDegree
import Septic.DerivativeEvaluation

/-! Записка 42, §7. Инъективность вычисления производной
на a + bs + s², где s³ = c и степень s над E равна трём. -/
namespace Septic
open Polynomial IntermediateField

variable {E P : Type} [Field E] [Field P] [Algebra E P]

theorem cubic_coefficients {s : P} (hd : (minpoly E s).natDegree = 3)
    {a b c : E} (h : algebraMap E P a + algebraMap E P b*s + algebraMap E P c*s^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let p := C a + C b * X + C c * X^2
  have he : aeval s p = 0 := by simpa [p] using h
  have hn : p.natDegree ≤ 2 := by unfold p; compute_degree!
  have hp : p = 0 := by
    by_contra hh
    have := natDegree_le_of_dvd (minpoly.dvd E s he) hh
    omega
  have hc (i : ℕ) : p.coeff i = 0 := by rw [hp,coeff_zero]
  simpa [p,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using
    And.intro (hc 0) (And.intro (hc 1) (hc 2))

variable {k : Type} [Field k] [Algebra k P] [CharZero P]

omit [CharZero P] in
theorem cube_derivative (d : Derivation k P P) {a b c s : P} (hs : s^3 = c) :
    3*c*d (a+b*s+s^2) = 3*c*d a + (3*c*d b + b*d c)*s + 2*d c*s^2 := by
  rw [← hs]
  simp only [map_add,d.leibniz,d.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

theorem cubic_kills [Algebra k E] {δ : Derivation k E E} {d : Derivation k P P}
    (hδ : ExtendsDerivation δ d) {s : P} (hd : (minpoly E s).natDegree = 3)
    {a b c : P} (hs : s^3 = c) (hn : c ≠ 0)
    (ha : a ∈ Set.range (algebraMap E P)) (hb : b ∈ Set.range (algebraMap E P))
    (hc : c ∈ Set.range (algebraMap E P)) (hu : d (a+b*s+s^2) = 0) :
    d a = 0 ∧ d b = 0 ∧ d c = 0 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  have he := (cube_derivative (a := algebraMap E P x) (b := algebraMap E P y) d hs).symm
  rw [hu,mul_zero,hδ x,hδ y,hδ z] at he
  have hh := cubic_coefficients hd (a := 3*z*δ x) (b := 3*z*δ y+y*δ z)
    (c := 2*δ z) (by simpa only [map_add,map_mul,map_ofNat] using he)
  have hc' := congrArg (algebraMap E P) hh.2.2
  have hb' := congrArg (algebraMap E P) hh.2.1
  have ha' := congrArg (algebraMap E P) hh.1
  simp only [map_add,map_mul,map_ofNat,map_zero] at hc' hb' ha'
  have hz := (mul_eq_zero.mp hc').resolve_left (by norm_num)
  rw [hz,mul_zero,add_zero] at hb'
  have hn' := mul_ne_zero (show (3 : P) ≠ 0 by norm_num) hn
  rw [hδ x,hδ y,hδ z]
  exact ⟨(mul_eq_zero.mp ha').resolve_left hn',(mul_eq_zero.mp hb').resolve_left hn',hz⟩

theorem kills_three {a b c : P} (ht : Algebra.trdeg k P = 3)
    (hi : AlgebraicIndependent k ![a,b,c]) (d : Derivation k P P)
    (h : d a = 0 ∧ d b = 0 ∧ d c = 0) : d = 0 := by
  by_contra hn
  let v : Fin 3 → constants d := ![⟨a,h.1⟩,⟨b,h.2.1⟩,⟨c,h.2.2⟩]
  have hv : (constants d).val ∘ v = ![a,b,c] := by funext i; fin_cases i <;> rfl
  rw [← hv] at hi
  have h' := AlgebraicIndependent.of_comp (constants d).val hi
  exact (trdeg_constants d hn ht).not_ge (by simpa using h'.cardinalMk_le_trdeg)

theorem cubic_injective [Algebra k E] [IsScalarTower k E P] [CharZero E]
    [Algebra.IsAlgebraic E P] {s : P} (hd : (minpoly E s).natDegree = 3)
    {a b c : P} (hs : s^3 = c) (ht : Algebra.trdeg k P = 3)
    (hi : AlgebraicIndependent k ![a,b,c])
    (ha : a ∈ Set.range (algebraMap E P)) (hb : b ∈ Set.range (algebraMap E P))
    (hc : c ∈ Set.range (algebraMap E P)) :
    Function.Injective (derivativeEval k E (a+b*s+s^2)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro δ hz
  have hu := cubic_kills (prolong_spec (P := P) δ) hd hs (hi.ne_zero 2) ha hb hc hz
  exact not_not.mp fun hn => (prolong_spec δ).ne_zero hn (kills_three ht hi _ hu)

end Septic
