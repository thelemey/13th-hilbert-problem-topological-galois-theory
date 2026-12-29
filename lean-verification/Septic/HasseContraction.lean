import Septic.HasseExpansion
import Septic.HasseColumnSpan
import Septic.HasseTranspose

/-! Записка 55. §§3–5. Вычисление после подстановки семнадцатых степеней в кососимметрическую форму, не зависящую от постоянных столбцов. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {four : Bool} {M : Type} [Field M] {t : M} {z : Label → M}

abbrev TestForm (M : Type) [Field M] (four : Bool) :=
  (Label → M) [⋀^Positions four]→ₗ[M] M

def IgnoresConstants (A : TestForm M four) :=
  ∀ (c : Positions four → M) (v : Positions four → Label → M),
    A (fun a i => c a + v a i) = A v

theorem form_ext (hz : Function.Injective z) {A : TestForm M four} (hc : IgnoresConstants A)
    (h : ∀ I, A (columns z I) = 0) : A = 0 := by
  have he : A.compLinearMap (mix z) = 0 := by
    apply sorted_ext
    intro I
    rw [AlternatingMap.compLinearMap_apply,mix_standard,h,AlternatingMap.zero_apply]
  apply AlternatingMap.ext
  intro v
  choose c u hu using fun a => mix_spans hz (v a)
  have hv : v = fun a i => c a + mix z (u a) i := by ext a i;exact hu a i
  rw [hv,hc c (fun a => mix z (u a))]
  exact DFunLike.congr_fun he u

theorem form_frobenius [CharP M 17] (h : ∀ i, f t t (t^6) (z i) = 0)
    {A : TestForm M four} (hc : IgnoresConstants A) (I : Parts four) :
    A (fun a i => columns z I a i ^ 17) =
      ∑ J : Parts four, A (columns z J) * (wedgeMatrix t J I).det := by
  simp_rw [power_mix h]
  rw [hc (fun a => entry t 0 (part I a)) (fun a => mix z (powerColumn t I a))]
  change A.compLinearMap (mix z) (powerColumn t I) = _
  rw [minors_expansion]
  simp only [AlternatingMap.compLinearMap_apply,mix_standard]
  rfl

variable {k : Type} [Field k] [Algebra k M]

theorem eval_minor_matrix (t : M) (J I : Parts four) :
    aeval t (wedgeMatrix (X:k[X]) J I).det = (wedgeMatrix t J I).det := by
  rw [AlgHom.map_det]
  congr 1
  ext a b
  exact (map_entry (aeval t : k[X] →ₐ[k] M).toRingHom X (part J a) (part I b)).trans
    (by change entry (aeval t (X:k[X])) _ _ = _;rw [aeval_X];rfl)

theorem eval_transformed [CharP M 17] (h : ∀ i, f t t (t^6) (z i) = 0)
    {A : TestForm M four} (hc : IgnoresConstants A) (P : Parts four → k[X])
    (hp : ∀ I, aeval t (P I) = A (columns z I)) (I : Parts four) :
    aeval t (transformed P I) = A (fun a i => columns z I a i ^ 17) := by
  rw [form_frobenius h hc,transformed,map_sum]
  simp only [map_mul,hp,eval_minor_matrix]

end Septic.HasseWitt
