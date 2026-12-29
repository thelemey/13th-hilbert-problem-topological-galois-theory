import Septic.HasseChooseScale
import Septic.HasseTripleEval

/-! Записка 55. §6. Вычисление на формальной кривой до и после деления на общий масштаб. -/
namespace Septic.HasseWitt
open IsLocalRing Finset Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {W : ValuationSubring K} {V : ValuationSubring Ω} {j : Resid W →+* Resid V}
variable {R S : Type} [CommRing R] [CommRing S]

noncomputable def onCurve (f : R →+* S) : Tri R →+* S[X] :=
  atThree (C.comp f) X X (X^6)

theorem map_curve (f : R →+* S) (P : Tri R) :
    (onCurve (RingHom.id R) P).map f = onCurve f P := by
  let j := mapRingHom f
  have hc : j.comp (C.comp (RingHom.id R)) = C.comp f :=
    RingHom.ext fun x => Polynomial.map_C (f:=f) (a:=x)
  have hx : j X = X := Polynomial.map_X f
  exact (map_three _ j _ _ _ P).trans (by rw [hc,map_pow,hx];rfl)

theorem eval_curve (f : R →+* K) (a : Ω) (P : Tri R) :
    aeval a (onCurve f P) = atThree ((algebraMap K Ω).comp f) a a (a^6) P := by
  let j := (aeval a : K[X] →ₐ[K] Ω).toRingHom
  have hc : j.comp (C.comp f) = (algebraMap K Ω).comp f :=
    RingHom.ext fun x => aeval_C a (f x)
  have hx : j X = a := aeval_X a
  exact (map_three _ j _ _ _ P).trans (by rw [hc,map_pow,hx])

theorem small_on_curve {f : R →+* K} {g : R →+* Resid W}
    (hf : ∀ i, Reduces W (f i) (g i)) {P : Tri R} (h : onCurve g P = 0) :
    SmallCoeffs W (onCurve f P) := by
  intro i
  have he := hf ((onCurve (RingHom.id R) P).coeff i)
  rwa [← coeff_map,← coeff_map,map_curve,map_curve,h,coeff_zero] at he

theorem ScaledCoeffs.specialize {P : K[X]} {a : Ω} {t : Resid V} {d : K}
    (h : ScaledCoeffs W d P) (hj : ExtendsPlace W V j) (ha : Reduces V a t) :
    Reduces V (aeval a P / algebraMap K Ω d) 0 := by
  let n := P.natDegree + 1
  have he (i : ℕ) : Reduces V ((P.coeff i • a^i) / algebraMap K Ω d) 0 := by
    have hu := (hj.map (h i)).mul (ha.pow i)
    rwa [map_zero,zero_mul,map_div₀,div_mul_eq_mul_div,← Algebra.smul_def] at hu
  have hh := Reduces.sum (range n) he
  simp only [div_eq_mul_inv,← Finset.sum_mul,sum_const_zero] at hh
  rw [aeval_eq_sum_range' (show P.natDegree < n from Nat.lt_succ_self _),div_eq_mul_inv]
  exact hh

end Septic.HasseWitt
