import Septic.InvariantFields
import Septic.RegularTensor

/-! Записка 42, §3. Константы в алгебраическом расширении.
Дифференцирование коэффициентов минимального многочлена и сравнение степеней. -/
namespace Septic
open Polynomial IntermediateField Module
open scoped IntermediateField Differential TensorProduct

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M]
    {δ : Derivation k E E} {d : Derivation k M M}

theorem ExtendsDerivation.minpoly_coeff (hd : ExtendsDerivation δ d)
    {x : M} (hi : IsIntegral E x) (hx : d x = 0) (n : ℕ) :
    δ ((minpoly E x).coeff n) = 0 := by
  letI : Differential E := ⟨δ.restrictScalars ℤ⟩
  letI : Differential M := ⟨d.restrictScalars ℤ⟩
  letI : DifferentialAlgebra E M := ⟨hd⟩
  let p := minpoly E x
  let q := Differential.mapCoeffs p
  have he : aeval x q = 0 := by
    have hh := Differential.deriv_aeval_eq x p
    rw [show aeval x p = 0 from minpoly.aeval _ _,map_zero,show x′ = 0 from hx,
      mul_zero,add_zero] at hh
    exact hh.symm
  have hq : q = 0 := by
    by_contra hn
    have hle : p.natDegree ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd E x he) hn
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree]
    change δ (p.coeff q.natDegree) = 0
    rcases hle.eq_or_lt with hh | hh
    · rw [← hh,show p.coeff p.natDegree = 1 from (minpoly.monic hi).coeff_natDegree,
        δ.map_one_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt hh,map_zero]
  change q.coeff n = 0
  rw [hq,coeff_zero]

theorem ExtendsDerivation.algebraic_constant (hd : ExtendsDerivation δ d)
    {x : M} (hi : IsIntegral E x) (hx : d x = 0) : IsAlgebraic (constants δ) x := by
  have hp : minpoly E x ∈ lifts (algebraMap (constants δ) E) :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_,hd.minpoly_coeff hi hx n⟩,rfl⟩
  obtain ⟨q,hq⟩ := hp
  change q.map (algebraMap (constants δ) E) = minpoly E x at hq
  refine ⟨q,fun he => minpoly.ne_zero hi ?_,?_⟩
  · rw [← hq,he,Polynomial.map_zero]
  · rw [← aeval_map_algebraMap E,hq]
    exact minpoly.aeval _ _

theorem ExtendsDerivation.algebraic_field [Algebra.IsAlgebraic E M]
    (hd : ExtendsDerivation δ d) : Algebra.IsAlgebraic (constants δ) hd.field := by
  constructor
  intro x
  have ha := hd.algebraic_constant
    (Algebra.IsAlgebraic.isAlgebraic (R := E) (x : M)).isIntegral x.property
  obtain ⟨p,hp,he⟩ := ha
  refine ⟨p,hp,hd.field.val.injective ?_⟩
  exact (show hd.field.val (aeval x p) = 0 by rw [← aeval_algHom_apply]; exact he).trans
    (map_zero hd.field.val).symm

theorem regular_constants [CharZero E] (δ : Derivation k E E) :
    algebraicClosure (constants δ) E = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have hh : δ z = 0 := kills_algebraic δ
    (fun a : constants δ => a.property) (mem_algebraicClosure_iff.mp hz)
  exact mem_bot.mpr ⟨⟨z,hh⟩,rfl⟩

end Septic
