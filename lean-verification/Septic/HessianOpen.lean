import Septic.FreeHessian
import Septic.UltraOpen
import Septic.UltraExtension

/-! Записки 47 и 49. Одно непустое главное открытое множество
семёрок с простым гессианом. Корни проверяются в расширенном поле. -/
namespace Septic
open Filter Polynomial
open scoped Ultra
namespace HessianFamily
variable {ι M : Type} [Field M] {U : Ultrafilter ι}

theorem large_simple (p : (ι → M)[X])
    (h : ∀ z, (p.map (germMap U M)).eval z = 0 →
      (derivative (p.map (germMap U M))).eval z ≠ 0) :
    ∀ᶠ i in (U : Filter ι), ∀ z : M,
      (p.map (Pi.evalRingHom (fun _ : ι => M) i)).eval z = 0 →
      (derivative (p.map (Pi.evalRingHom (fun _ : ι => M) i))).eval z ≠ 0 := by
  classical
  by_contra hn
  let e (i : ι) := Pi.evalRingHom (fun _ : ι => M) i
  have hb : ∀ᶠ i in (U : Filter ι), ∃ z, (p.map (e i)).eval z = 0 ∧
      (derivative (p.map (e i))).eval z = 0 := by
    have hu := (U.em fun i => ∀ z, (p.map (e i)).eval z = 0 →
      (derivative (p.map (e i))).eval z ≠ 0).resolve_left hn
    filter_upwards [hu] with i hi
    push Not at hi
    exact hi
  let z (i : ι) := Classical.epsilon fun a : M => (p.map (e i)).eval a = 0 ∧
    (derivative (p.map (e i))).eval a = 0
  have hz : ∀ᶠ i in (U : Filter ι), (p.map (e i)).eval (z i) = 0 ∧
      (derivative (p.map (e i))).eval (z i) = 0 :=
    hb.mono fun _ hi => Classical.epsilon_spec hi
  apply h (germMap U M z)
  · rw [eval_map,eval₂_at_apply]
    apply (large_eq (p.eval z) 0).mpr
    filter_upwards [hz] with i hi
    simpa only [eval_map,eval₂_at_apply] using
      (show (p.map (e i)).eval (e i z) = 0 from hi.1)
  · rw [derivative_map,eval_map,eval₂_at_apply]
    apply (large_eq ((derivative p).eval z) 0).mpr
    filter_upwards [hz] with i hi
    simpa only [derivative_map,eval_map,eval₂_at_apply] using
      (show (derivative (p.map (e i))).eval (e i z) = 0 from hi.2)

theorem large_hessian (x : ι → Label → M) (h : SimpleHessian (ultraTuple U x)) :
    ∀ᶠ i in (U : Filter ι), SimpleHessian (x i) := by
  let w (j : Label) (i : ι) := x i j
  let p := poly w
  have he : p.map (germMap U M) = hessian7 (sevenPolynomial (ultraTuple U x)) := mapped _ _
  have hn : germMap U M (p.coeff 10) ≠ 0 := by rw [← coeff_map,he]; exact h.1
  have hl := large_simple (U := U) p (by rw [he]; exact h.2)
  filter_upwards [germ_nonzero.mp hn,hl] with i hi hs
  let e := Pi.evalRingHom (fun _ : ι => M) i
  have hh : p.map e = hessian7 (sevenPolynomial (x i)) := mapped _ _
  unfold SimpleHessian
  rw [← hh]
  exact ⟨by rw [coeff_map]; exact hi,hs⟩

end HessianFamily

theorem hessian_open (M N : Type) [Field M] [Field N] [CharZero N]
    [Algebra M N] [Algebra.IsAlgebraic M N] :
    ∃ p : MvPolynomial Label M, p ≠ 0 ∧ ∀ t : Label → M,
      MvPolynomial.eval t p ≠ 0 → SimpleHessian (algebraMap M N ∘ t) := by
  apply ultra_open (fun t : Label → M => t) (fun t => SimpleHessian (algebraMap M N ∘ t))
  intro U hu
  have hi := ultra_extend (N := N) hu
  let w (t : Label → M) := algebraMap M N ∘ t
  have he : ultraEmbedding U M N ∘ ultraTuple U (fun t : Label → M => t) =
      ultraTuple U w := by rfl
  rw [he] at hi
  exact HessianFamily.large_hessian (U := U) w (independent_hessian hi)

end Septic
