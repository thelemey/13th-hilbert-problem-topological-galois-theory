import Septic.HasseTripleEval
import Mathlib.Tactic.LinearCombination

/-! Записка 55. §6. Два разделённых приращения. Их вычеты в одной точке совпадают с частными производными. -/
namespace Septic.HasseWitt
open MvPolynomial
variable {R S Ω : Type} [CommRing R] [CommRing S] [Field Ω] {V : ValuationSubring Ω}
    {f : R →+* Ω} {g : R →+* Resid V} (hf : ∀ a, Reduces V (f a) (g a))
    {a b c B C : Ω} {t u v : Resid V}
    (ha : Reduces V a t) (hb : Reduces V b u) (hc : Reduces V c v)
    (hB : Reduces V B u) (hC : Reduces V C v)

include hf ha hb hc hB hC in
theorem divided (P : Tri R) :
    ∃ d e : Ω, Reduces V d (atThree g t u v (pderiv 1 P)) ∧
      Reduces V e (atThree g t u v (pderiv 2 P)) ∧
      atThree f a B C P - atThree f a b c P = d * (B-b) + e * (C-c) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,0,?_,?_,?_⟩
    · rw [pderiv_C,map_zero];exact Reduces.zero V
    · rw [pderiv_C,map_zero];exact Reduces.zero V
    simp [atThree_C]
  | add p q hp hq =>
    obtain ⟨d,e,hd,he,hp⟩ := hp
    obtain ⟨d',e',hd',he',hq⟩ := hq
    refine ⟨d+d',e+e',?_,?_,?_⟩
    · rw [map_add,map_add];exact hd.add hd'
    · rw [map_add,map_add];exact he.add he'
    rw [map_add,map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    obtain ⟨d,e,hd,he,hp⟩ := hp
    let x := ![a,B,C] i
    let y := ![a,b,c] i
    let z := ![t,u,v] i
    let w := atThree f a b c p
    have hw := reduce_three hf ha hb hc p
    have hx : Reduces V x z := by
      fin_cases i
      · exact ha
      · exact hB
      · exact hC
    have hi (j : Fin 3) : Reduces V (if i = j then (1:Ω) else 0)
        (if i = j then (1:Resid V) else 0) := by
      split
      · exact Reduces.one V
      exact Reduces.zero V
    refine ⟨d*x + w*(if i = 1 then 1 else 0),e*x + w*(if i = 2 then 1 else 0),?_,?_,?_⟩
    · rw [pderiv_mul,map_add,map_mul,map_mul,derivative_variable,atThree_X]
      exact (hd.mul hx).add (hw.mul (hi 1))
    · rw [pderiv_mul,map_add,map_mul,map_mul,derivative_variable,atThree_X]
      exact (he.mul hx).add (hw.mul (hi 2))
    have hj : x-y = (if i = 1 then 1 else 0)*(B-b) + (if i = 2 then 1 else 0)*(C-c) := by
      fin_cases i <;> simp [x,y]
    rw [map_mul,map_mul,atThree_X,atThree_X]
    change atThree f a B C p*x - w*y = _
    change atThree f a B C p-w = _ at hp
    linear_combination x*hp + w*hj

end Septic.HasseWitt
