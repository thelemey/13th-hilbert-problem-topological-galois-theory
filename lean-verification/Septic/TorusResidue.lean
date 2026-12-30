import Septic.TorusRationalValue
import Septic.HasseGaussTranscendental

/-! Записка 57. §2. Поле вычетов мономиального нормирования и его продолжение на алгебраическое расширение. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x y : Fin n → Ω} {a b : Ω}
open MvPolynomial IntermediateField
variable [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))
    (hx : ∀ i, x i ≠ 0) (hi : Function.Injective (powerValue V x))

include hc hx

theorem leading_residue (P : MvPolynomial (Fin n) k) (d : Fin n →₀ ℕ)
    (hl : V.valuation (aeval x P - term x P d) < powerValue V x d) :
    Reduces V (aeval x P / (∏ i, x i ^ d i)) (algebraMap k (Resid V) (P.coeff d)) := by
  let w := ∏ i, x i ^ d i
  have hw : w ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)
  have hh : Reduces V ((aeval x P - term x P d)/w) 0 := by
    rw [reduces_zero_iff,map_div₀,div_lt_one₀ (lt_of_le_of_ne zero_le'
      ((map_ne_zero _).mpr hw).symm)]
    exact hl
  have he := hh.add (hc (P.coeff d))
  unfold term at he
  rw [sub_div,mul_div_cancel_right₀ _ hw,sub_add_cancel,zero_add] at he
  exact he

include hi

theorem rational_residue : BaseResidue (generated k x) k V := by
  intro z t ht
  change Reduces V z.val t at ht
  by_cases hn : t = 0
  · exact ⟨0,(map_zero _).trans hn.symm⟩
  have hu : V.valuation z.val = 1 := by
    obtain ⟨u,he,hr⟩ := ht
    rw [← he]
    exact (V.valuation_eq_one_iff u).mp ((IsLocalRing.residue_ne_zero_iff_isUnit u).mp
      (by rwa [hr]))
  obtain ⟨P,Q,he⟩ := (mem_adjoin_range_iff k x z.val).mp z.property
  have hz := ht.ne_zero hn
  rw [he] at hz hu ht
  have hp : P ≠ 0 := by rintro rfl;simp at hz
  have hq : Q ≠ 0 := by rintro rfl;simp at hz
  obtain ⟨d,hd,_,hP,hl⟩ := initial_term (constants_unit hc) hx hi hp
  obtain ⟨e,he',_,hQ,hr⟩ := initial_term (constants_unit hc) hx hi hq
  have hne : aeval x Q ≠ 0 := fun h => hz (by rw [h,div_zero])
  rw [map_div₀,div_eq_one_iff_eq ((map_ne_zero _).mpr hne),hP,hQ] at hu
  obtain rfl := hi hu
  have hcq := (map_ne_zero (algebraMap k (Resid V))).mpr (mem_support_iff.mp he')
  have hh := (leading_residue hc hx P d hl).div (leading_residue hc hx Q d hr) hcq
  rw [div_div_div_cancel_right₀ (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero (d i) (hx i)))] at hh
  exact ⟨P.coeff d / Q.coeff d,(map_div₀ _ _ _).trans (hh.unique ht)⟩

theorem all_residues [IsAlgClosed k] [Algebra.IsAlgebraic (generated k x) Ω] :
    Function.Surjective (algebraMap k (Resid V)) := by
  intro t
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=V) t
  have ht : Reduces V u.val t := ⟨u,rfl,hu⟩
  have ha := (rational_residue hc hx hi).algebraic ht
    (Algebra.IsAlgebraic.isAlgebraic (R:=generated k x) u.val)
  have hh := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k (Resid V))] at hh
  exact hh

end Septic.Torus
