import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Записка 58. §3. Устранение полюса с помощью ряда Мангольдта по единственному классу вычетов. -/
namespace Septic.Price
open MeasureTheory Filter
open scoped Topology
namespace Counting
noncomputable section

open ArithmeticFunction.vonMangoldt
open scoped ArithmeticFunction.vonMangoldt

def series (s : ℂ) := LSeries (fun n => (Λ n : ℂ)) s

def regular (s : ℂ) := LFunctionResidueClassAux (1 : ZMod 1) s

theorem regular_continuous : ContinuousOn regular {s : ℂ | 1 ≤ s.re} :=
  continuousOn_LFunctionResidueClassAux _

theorem regular_eq {s : ℂ} (hs : 1 < s.re) :
    regular s = series s - 1 / (s - 1) := by
  have he : residueClass (1 : ZMod 1) = fun n => Λ n := by
    funext n
    exact Set.indicator_of_mem (by exact Subsingleton.elim _ _) _
  have hh := eqOn_LFunctionResidueClassAux (show IsUnit (1 : ZMod 1) from isUnit_one)
    (show s ∈ {z : ℂ | 1 < z.re} from hs)
  rw [he,Nat.totient_one,Nat.cast_one,inv_one] at hh
  exact hh

def boundary (s : ℂ) := (regular (s+1) - 1) / (s+1)

theorem boundary_continuous : ContinuousOn boundary {s : ℂ | 0 ≤ s.re} := by
  refine ((regular_continuous.comp (continuous_id.add continuous_const).continuousOn
    (show Set.MapsTo (fun z : ℂ => z+1) {s | 0 ≤ s.re} {s | 1 ≤ s.re} from ?_)).sub
      continuousOn_const).div (continuous_id.add continuous_const).continuousOn ?_
  · intro s hs
    change 0 ≤ s.re at hs
    change 1 ≤ (s+1).re
    simpa using hs
  intro s hs h
  change 0 ≤ s.re at hs
  have hh := congrArg Complex.re h
  change (s+1).re = (0:ℂ).re at hh
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
  linarith

theorem boundary_eq {s : ℂ} (hs : 0 < s.re) :
    boundary s = series (s+1) / (s+1) - 1 / s := by
  have ht : 1 < (s+1).re := by simpa using hs
  have hn : s ≠ 0 := by intro h;rw [h,Complex.zero_re] at hs;exact lt_irrefl _ hs
  have hv : s+1 ≠ 0 := by intro h;rw [h,Complex.zero_re] at ht;norm_num at ht
  rw [boundary,regular_eq ht,add_sub_cancel_right]
  field_simp
  ring

end

end Counting

end Septic.Price
