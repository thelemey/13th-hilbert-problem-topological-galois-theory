import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Henselian

/-! Вспомогательный результат для записки 41, §3. Полнота кольца
формальных рядов по идеалу переменной и подъём простого корня. -/
namespace Septic.Curve
open PowerSeries

variable {k : Type} [CommRing k]

theorem series_complete (k : Type) [CommRing k] :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) k⟦X⟧ := by
  refine IsAdicComplete.mk (toIsHausdorff := ?_) (toIsPrecomplete := ?_)
  · constructor
    intro x h
    simp only [SModEq.sub_mem,Algebra.id.smul_eq_mul,Ideal.mul_top,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff,sub_zero] at h
    ext i
    simpa using h (i+1) i (Nat.lt_succ_self _)
  · constructor
    intro f h
    refine ⟨mk (fun i => coeff i (f (i+1))),?_⟩
    simp only [SModEq.sub_mem,Algebra.id.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,X_pow_dvd_iff,map_sub,sub_eq_zero,coeff_mk] at h ⊢
    intro n i hi
    exact (h (show i + 1 ≤ n from hi) i (Nat.lt_succ_self _)).symm

theorem series_lift (P : Polynomial k⟦X⟧) (hm : P.Monic) (a : k)
    (h : constantCoeff (P.eval (C a)) = 0)
    (hd : IsUnit (constantCoeff (P.derivative.eval (C a)))) :
    ∃ b : k⟦X⟧, P.eval b = 0 ∧ constantCoeff b = a := by
  let I := Ideal.span {(X : k⟦X⟧)}
  letI : IsAdicComplete I k⟦X⟧ := series_complete k
  have ha : P.eval (C a) ∈ I := Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr h)
  have hu := (isUnit_iff_constantCoeff.mpr hd).map (Ideal.Quotient.mk I)
  obtain ⟨b,hb,hb'⟩ := HenselianRing.is_henselian P hm (C a) ha hu
  refine ⟨b,hb,?_⟩
  have he := X_dvd_iff.mp (Ideal.mem_span_singleton.mp hb')
  simpa [sub_eq_zero] using he

end Septic.Curve
