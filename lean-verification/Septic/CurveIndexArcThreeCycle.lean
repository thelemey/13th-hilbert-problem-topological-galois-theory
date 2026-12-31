import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 04. §2, лемма 3. Цикл порядка три на корнях неприводимой кубики в алгебраическом замыкании. -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : K[X]}

theorem cubic_cycle (F : Type) [Field F] [Algebra K F] [IsAlgClosure K F] [CharZero K]
    (hp : Irreducible p) (hd : p.natDegree = 3) :
    ∃ (β : F ≃ₐ[K] F) (z : F), β z ≠ z ∧ β (β (β z)) = z ∧ aeval z p = 0 := by
  letI : IsAlgClosed F := IsAlgClosure.isAlgClosed K
  letI : Fact (p.Splits (algebraMap K F)) := ⟨IsAlgClosed.splits_codomain p⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc := Gal.prime_degree_dvd_card hp (by rw [hd];decide)
  rw [hd] at hc
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 3 hc
  have hn : g ≠ 1 := by intro h;rw [h,orderOf_one] at hg;contradiction
  have hm : ∃ z : p.rootSet F, g • z ≠ z := by
    by_contra! h
    apply hn
    apply Gal.galActionHom_injective p F
    rw [map_one]
    exact Equiv.ext h
  obtain ⟨z,hz⟩ := hm
  obtain ⟨β,rfl⟩ := Gal.restrict_surjective p F g
  have he : Gal.restrict p F β ^ 3 = 1 := hg ▸ pow_orderOf_eq_one _
  refine ⟨β,z,?_,?_,(mem_rootSet.mp z.property).2⟩
  · intro h
    apply hz
    exact Subtype.ext ((Gal.restrict_smul β z).trans h)
  have hh : Gal.restrict p F β ^ 3 • z = z := by rw [he,one_smul]
  rw [show (3:ℕ) = 1+(1+1) by decide,pow_add,pow_add,pow_one,mul_smul,mul_smul] at hh
  simpa only [Gal.restrict_smul] using congrArg Subtype.val hh

end Septic.CurveIndex
