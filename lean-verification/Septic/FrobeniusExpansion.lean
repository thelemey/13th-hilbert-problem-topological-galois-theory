import Septic.FrobeniusGenerator
import Septic.FrobeniusPrimitive

/-! Записка 54. §5. Разложение по степеням разделяющего параметра и ядро дифференцирования. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}

theorem decomposition (h : CurveField k R) (hn : x ∉ pBase k R) (y : R) :
    ∃ b : ℕ → R, y = ∑ i ∈ range 17, (b i)^17*x^i := by
  let E := pBase k R
  have hp := power_mem k x
  have hi := integral_p hp
  obtain ⟨P,hP⟩ := eval_onto hi (generate h hn) y
  let Q := P %ₘ minpoly E x
  have hm := minpoly.monic hi
  have hd : (minpoly E x).natDegree = 17 := by
    rw [minpoly_p hp hn,natDegree_X_pow_sub_C]
  have hu : minpoly E x ≠ 1 := fun he => by rw [he,natDegree_one] at hd; contradiction
  have hq : Q.natDegree < 17 := (natDegree_modByMonic_lt P hm hu).trans_eq hd
  have he : aeval x Q = y := (aeval_modByMonic_eq_self_of_root hm (minpoly.aeval E x)).trans hP
  have hb (i : ℕ) : ∃ b : R, b^17 = algebraMap E R (Q.coeff i) := by
    obtain ⟨b,_,h⟩ := mem_powers.mp (Q.coeff i).property
    exact ⟨b,h⟩
  choose b hb using hb
  refine ⟨b,?_⟩
  simpa only [hb,Algebra.smul_def] using he.symm.trans (aeval_eq_sum_range' hq x)

theorem derivative_zero (d : Derivation k R R) (hx : x ∈ pBase k R) : d x = 0 := by
  obtain ⟨b,_,rfl⟩ := mem_powers.mp hx
  exact derivative_power d b

theorem derivative_ne (h : CurveField k R) (hd : d ≠ 0) (hn : x ∉ pBase k R) :
    d x ≠ 0 := by
  intro he
  apply hd
  ext y
  obtain ⟨b,hb⟩ := decomposition h hn y
  change d y = 0
  rw [hb,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [d.leibniz,derivative_power,smul_zero,add_zero,d.leibniz_pow,he]
  simp

theorem kernel (h : CurveField k R) (hd : d ≠ 0) : d x = 0 ↔ x ∈ pBase k R :=
  ⟨fun he => Classical.byContradiction fun hn => derivative_ne h hd hn he,derivative_zero d⟩

theorem derivative_ratio (h : CurveField k R) (hn : x ∉ pBase k R)
    (d δ : Derivation k R R) (a : R) : d a * δ x = δ a * d x := by
  have hz : δ x • d - d x • δ = 0 := by
    by_contra hh
    apply derivative_ne h hh hn
    simp [mul_comm]
  have hh := DFunLike.congr_fun hz a
  simpa only [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,Derivation.zero_apply,
    sub_eq_zero,mul_comm] using hh

end Septic.Frobenius
