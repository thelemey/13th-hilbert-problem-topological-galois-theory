import Septic.CurveIndexArcPairs

/-! Записка 04. §2, лемма 3. Три различных остаточных корня просты, их произведение вычисляется по Виету. -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : K[X]}
variable {t : F} {a : Fin 3 → F} {β : F ≃ₐ[K] F}

theorem three_simple {a b c r s t : F}
    (hr : auxCubic a b c r = 0) (hs : auxCubic a b c s = 0) (ht : auxCubic a b c t = 0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) : auxSlope a b r ≠ 0 := by
  obtain ⟨ha,hb,_⟩ := arc_vieta hr hs ht hrs hrt hst
  have he : auxSlope a b r = (r-s)*(r-t) := by
    unfold auxSlope
    linear_combination 2*r*ha - hb
  rw [he]
  exact mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)

theorem residual_of_distinct (hi : Function.Injective a) (hr : ∀ i, remCubic t (a i) = 0) :
    ResidualTriple t a := by
  have hh (i : Fin 3) : tailEquation ![1,1,1,t] (a i) = 0 := by rw [residual_eq,hr]
  refine ⟨hi,hr,fun i => ?_⟩
  have hs (i j k : Fin 3) (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) :=
    three_simple (hh i) (hh j) (hh k) (hi.ne h) (hi.ne h') (hi.ne h'')
  fin_cases i
  · exact hs 0 1 2 (by decide) (by decide) (by decide)
  · exact hs 1 0 2 (by decide) (by decide) (by decide)
  exact hs 2 0 1 (by decide) (by decide) (by decide)

theorem ResidualTriple.product (ha : ResidualTriple t a) :
    ∏ i, a i = -(10+6*t+3*t^2+t^3) := by
  have hh (i : Fin 3) : auxCubic (3+t) (6+3*t+t^2) (10+6*t+3*t^2+t^3) (a i) = 0 :=
    ha.root i
  have he := (arc_vieta (hh 0) (hh 1) (hh 2) (ha.inj.ne (by decide))
    (ha.inj.ne (by decide)) (ha.inj.ne (by decide))).2.2
  simpa [Fin.prod_univ_succ,mul_assoc] using he

end Septic.CurveIndex
