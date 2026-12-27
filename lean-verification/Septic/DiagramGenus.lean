import Septic.QuarticGenus
import Septic.CoverDomain
import Septic.MappedNormals

/-! Записка 47. Вычисление рода непосредственно в поле,
порождённом координатами общей точки диаграммы. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}
variable {A : Form F} {t : M}
open Polynomial

theorem leading_generic (hd : jDen (branchQuartic A) ≠ 0) (hx : Transcendental F x) :
    specialize (mapForm (algebraMap F M) A) x 2 ≠ 0 := by
  intro he
  apply hx
  refine ⟨columnPolynomial A 2,last_column_nonzero hd,?_⟩
  simpa [columnPolynomial,specialize,mapForm,quad,transpose] using he

theorem specialize_mem (D : IntermediateField F M) (hx : x ∈ D) (A : Form F) (i) :
    specialize (mapForm (algebraMap F M) A) x i ∈ D := by
  have hh : x^2 ∈ D := by rw [sq]; exact D.mul_mem hx hx
  exact D.add_mem (D.add_mem (D.algebraMap_mem _) (D.mul_mem (D.algebraMap_mem _) hx))
    (D.mul_mem (D.algebraMap_mem _) hh)

theorem diagram_generates [CharZero M] (hd : jDen (branchQuartic A) ≠ 0)
    (hx : Transcendental F x) (hg : PairGenerates F x t) :
    PairGenerates F x (alongT (mapForm (algebraMap F M) A) x t) := by
  let B := mapForm (algebraMap F M) A
  intro D h1 h2
  apply hg D h1
  have hh := D.div_mem (D.sub_mem h2 (specialize_mem D h1 A 1))
    (D.mul_mem (D.add_mem D.one_mem D.one_mem) (specialize_mem D h1 A 2))
  have he : lowerCover B (liftCover B (x,t)) = (x,t) := lower_lift B (leading_generic hd hx)
  exact (show (lowerCover B (liftCover B (x,t))).2 = t from congrArg Prod.snd he) ▸
    (show (lowerCover B (liftCover B (x,t))).2 ∈ D by
      simpa only [lowerCover,liftCover,B,one_add_one_eq_two] using hh)

theorem diagram_genus [CharZero M] [IsAlgClosed F] (hd : jDen (branchQuartic A) ≠ 0)
    (hx : Transcendental F x) (hg : PairGenerates F x t)
    (he : atPair (mapForm (algebraMap F M) A) x t = 0) :
    CurveField F M ∧ gapGenus F M = 1 := by
  apply quartic_genus hd hx (diagram_generates hd hx hg)
  rw [quartic_map,cover_equation,he,mul_zero,sub_zero]

theorem generic_second [CharZero M] [IsAlgClosed M]
    (hd : jDen (branchQuartic A) ≠ 0) (hx : Transcendental F x) :
    ∃ t, atPair (mapForm (algebraMap F M) A) x t = 0 := by
  let B := mapForm (algebraMap F M) A
  have hn : specialize B x 2 ≠ 0 := leading_generic hd hx
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (quarticAt (branchQuartic B) x) (n := 2) (by decide)
  let P := lowerCover B (x,y)
  have he : alongT B x P.2 = y := congrArg Prod.snd (lift_lower B (P := (x,y)) hn)
  refine ⟨P.2,?_⟩
  have hh := cover_equation B x P.2
  rw [he,hy,eq_sub_iff_add_eq,add_eq_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hn)

end Septic.Diagram
