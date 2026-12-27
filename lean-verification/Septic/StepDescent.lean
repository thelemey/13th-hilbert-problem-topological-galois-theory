import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Записки 02, 39. Спуск одного шага через коэффициенты минимального
многочлена. Не требуется ни нормальность расширения, ни простота группы. -/

namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField

variable {E M Ω : Type} [Field E] [Field M] [Field Ω]
    [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω]

/-- Every coefficient of the smaller minimal polynomial stays algebraic
over the parameter field. The assertion follows by taking a monic factor. -/
theorem algebraic_coeff (F : Type) [Field F] [Algebra F M] [Algebra F Ω]
    [IsScalarTower F M Ω] {x : Ω} (hx : IsAlgebraic F x) (n : ℕ) :
    IsAlgebraic F ((minpoly M x).coeff n) := by
  have h := integralClosure.mem_lifts_of_monic_of_dvd_map M
    (minpoly.monic hx.isIntegral) (minpoly.monic (hx.tower_top M).isIntegral)
    (minpoly.dvd_map_of_isScalarTower F M x)
  obtain ⟨a,ha⟩ := (lifts_iff_coeff_lifts _).mp h n
  rw [← ha]
  exact (show IsIntegral F (a : M) from a.property).isAlgebraic

/-- A nontrivial intersection of M with E(x) forces the minimal polynomial
of x to drop in degree upon extending scalars from E to M. -/
theorem degree_drop {x : Ω} (hx : IsAlgebraic E x)
    {z : M} (hz : z ∉ (⊥ : IntermediateField E M))
    (hm : algebraMap M Ω z ∈ E⟮x⟯) :
    (minpoly M x).natDegree < (minpoly E x).natDegree := by
  let pb := IntermediateField.adjoin.powerBasis hx.isIntegral
  obtain ⟨P,hd,he⟩ := pb.exists_eq_aeval ⟨_,hm⟩
  have hev : aeval x P = algebraMap M Ω z := by
    have e := congrArg (E⟮x⟯.val) he
    rw [← aeval_algHom_apply] at e
    exact e.symm
  let Q := P.map (algebraMap E M) - C z
  have hdeg : Q.natDegree = P.natDegree := by
    unfold Q
    rw [natDegree_sub_C, natDegree_map_eq_of_injective (algebraMap E M).injective]
  have hQ : Q ≠ 0 := by
    intro h
    have hc := congrArg (fun p : M[X] => p.coeff 0) (sub_eq_zero.mp h)
    simp only [coeff_map, coeff_C_zero] at hc
    exact hz (mem_bot.mpr ⟨_,hc⟩)
  have heQ : aeval x Q = 0 := by
    rw [show Q = P.map (algebraMap E M) - C z from rfl, map_sub,
      aeval_map_algebraMap, aeval_C, hev, sub_self]
  exact (natDegree_le_of_dvd (minpoly.dvd M x heQ) hQ).trans_lt (hdeg ▸ hd)

/-- A drop in degree yields a coefficient outside E. -/
theorem new_coeff {x : Ω} (hx : IsAlgebraic E x)
    (hd : (minpoly M x).natDegree < (minpoly E x).natDegree) :
    ∃ n : ℕ, (minpoly M x).coeff n ∉ (⊥ : IntermediateField E M) := by
  by_contra! h
  have hl : minpoly M x ∈ lifts (algebraMap E M) :=
    (lifts_iff_coeff_lifts _).mpr fun n => mem_bot.mp (h n)
  obtain ⟨p,hp⟩ := hl
  change p.map (algebraMap E M) = minpoly M x at hp
  have hn : p ≠ 0 := by
    intro he
    rw [he, Polynomial.map_zero] at hp
    exact minpoly.ne_zero (hx.tower_top M).isIntegral hp.symm
  have he : aeval x p = 0 := by
    rw [← aeval_map_algebraMap M, hp, minpoly.aeval]
  rw [← hp, natDegree_map_eq_of_injective (algebraMap E M).injective] at hd
  exact hd.not_ge (natDegree_le_of_dvd (minpoly.dvd E x he) hn)

/-- If adjoining an element algebraic over F cuts into M, a single
coefficient already lies in M outside E and is algebraic over the same F. -/
theorem descend_step (F : Type) [Field F] [Algebra F E] [Algebra F M]
    [Algebra F Ω] [IsScalarTower F E M] [IsScalarTower F E Ω] [IsScalarTower F M Ω]
    {x : Ω} (hx : IsAlgebraic F x) {z : M}
    (hz : z ∉ (⊥ : IntermediateField E M)) (hm : algebraMap M Ω z ∈ E⟮x⟯) :
    ∃ y : M, y ∉ (⊥ : IntermediateField E M) ∧ IsAlgebraic F y := by
  obtain ⟨n,hn⟩ := new_coeff (hx.tower_top E) (degree_drop (hx.tower_top E) hz hm)
  exact ⟨_, hn, algebraic_coeff F hx n⟩

end Septic
