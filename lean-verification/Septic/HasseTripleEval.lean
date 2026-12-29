import Septic.Reduction
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Записка 55. §6. Вычисление полинома трёх переменных и его поперечных производных над произвольным кольцом коэффициентов. -/
namespace Septic.HasseWitt
open MvPolynomial
variable {R S Ω : Type} [CommRing R] [CommRing S] [Field Ω] {V : ValuationSubring Ω}
    {f : R →+* Ω} {g : R →+* Resid V} (hf : ∀ a, Reduces V (f a) (g a))
    {a b c B C : Ω} {t u v : Resid V}
    (ha : Reduces V a t) (hb : Reduces V b u) (hc : Reduces V c v)
    (hB : Reduces V B u) (hC : Reduces V C v)

abbrev Tri (R : Type) [CommRing R] := MvPolynomial (Fin 3) R
noncomputable def atThree (f : R →+* S) (a b c : S) : Tri R →+* S :=
  eval₂Hom f ![a,b,c]

theorem atThree_C (f : R →+* S) (a b c : S) (r : R) :
    atThree f a b c (MvPolynomial.C r) = f r := eval₂Hom_C _ _ _

theorem atThree_X (f : R →+* S) (a b c : S) (i : Fin 3) :
    atThree f a b c (X i) = ![a,b,c] i := eval₂Hom_X' _ _ _

theorem map_three {T : Type} [CommRing T] (f : R →+* S) (j : S →+* T)
    (a b c : S) (P : Tri R) :
    j (atThree f a b c P) = atThree (j.comp f) (j a) (j b) (j c) P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [atThree_C,atThree_C,RingHom.comp_apply]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,atThree_X,atThree_X,hp]
    fin_cases i <;> rfl

include hf ha hb hc in
theorem reduce_three (P : Tri R) :
    Reduces V (atThree f a b c P) (atThree g t u v P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [atThree_C,atThree_C];exact hf _
  | add p q hp hq => rw [map_add,map_add];exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,atThree_X,atThree_X]
    apply hp.mul
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

theorem derivative_variable (g : R →+* S) (t u v : S) (i j : Fin 3) :
    atThree g t u v (pderiv j (X i)) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [h]

end Septic.HasseWitt
