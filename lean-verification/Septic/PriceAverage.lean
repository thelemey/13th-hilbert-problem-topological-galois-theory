import Septic.PricePolynomialAction
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Записка 58. §2. Усреднение переменным множителем сохраняет простое уравнение. -/
namespace Septic.Price
open MvPolynomial IntermediateField Module
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {x : Fin n → M}
variable {G : Type} [Group G] {σ : G →* (M ≃ₐ[k] M)} {τ : G →* (U ≃ₐ[k] U)}
    {L : G → Fin n → MvPolynomial (Fin n) k}

variable (h : Coordinates σ x L) (hi : AlgebraicIndependent k x) (ht : Over σ τ)
    {p : MvPolynomial (Fin n) U} (hp : p ≠ 0)
    (hq : ∀ q, aeval x q = 0 ↔ p ∣ q)
open Finset

include h hi ht hq hp in
theorem transform_factor (g : G) : ∃ a : U, act τ L g p = C a * p := by
  have hd (r : G) : p ∣ act τ L r p := by
    rw [← hq,act_eval h ht,(hq p).mpr (dvd_refl _),map_zero]
  have he := map_dvd (act τ L g) (hd g⁻¹)
  rw [act_mul h hi,mul_inv_cancel,act_one h hi] at he
  obtain ⟨b,hb⟩ := hd g
  rw [hb] at he
  obtain ⟨c,hc⟩ := he
  have hu : IsUnit b := isUnit_of_mul_eq_one b c (mul_left_cancel₀ hp (by
    rw [← mul_assoc,← hc,mul_one]))
  obtain ⟨a,_,ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨a,by rw [hb,ha,mul_comm]⟩

variable [Fintype G]

include h hi hp in
theorem average_ne_zero (hu : Function.Injective τ) :
    ∃ a : U, (∑ g, act τ L g (C a * p)) ≠ 0 := by
  by_contra! hn
  have hl : LinearIndependent U (fun g : G => (τ g : U → U)) :=
    (linearIndependent_monoidHom U U).comp
      (fun g => (τ g).toAlgHom.toRingHom.toMonoidHom)
      (fun _ _ he => hu (AlgEquiv.ext fun a => DFunLike.congr_fun he a))
  apply hp
  apply MvPolynomial.ext
  intro i
  let w (g : G) := coeff i (act τ L g p)
  have he : ∑ g, w g • (τ g : U → U) = 0 := by
    funext a
    rw [Finset.sum_apply]
    have hs := congrArg (coeff i) (hn a)
    simpa only [map_mul,act_const,coeff_sum,coeff_C_mul,coeff_zero,Pi.smul_apply,
      Pi.zero_apply,smul_eq_mul,mul_comm,w] using hs
  have hw : coeff i (act τ L 1 p) = 0 := Fintype.linearIndependent_iff.mp hl w he 1
  rw [act_one h hi] at hw
  rw [hw,coeff_zero]

include h hi ht hp hq in
theorem invariant_equation (hu : Function.Injective τ) :
    ∃ r : MvPolynomial (Fin n) U, r ≠ 0 ∧ (∀ q, aeval x q = 0 ↔ r ∣ q) ∧
      ∀ g, act τ L g r = r := by
  obtain ⟨a,ha⟩ := average_ne_zero h hi hp hu
  choose b hb using transform_factor h hi ht hp hq
  let u := ∑ g, τ g a * b g
  have he : ∑ g, act τ L g (C a * p) = C u * p := by
    simp only [map_mul,act_const,hb,← mul_assoc,u,map_sum,Finset.sum_mul]
  refine ⟨_,ha,?_,?_⟩
  · intro q
    rw [he,hq]
    rw [he] at ha
    have hn : u ≠ 0 := by
      intro hz
      rw [hz,map_zero,zero_mul] at ha
      exact ha rfl
    have hh : C u * p ∣ p := by
      refine ⟨C (u⁻¹),?_⟩
      rw [mul_comm (C u),mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,mul_one]
    exact ⟨hh.trans,fun h => (dvd_mul_left p (C u)).trans h⟩
  intro g
  rw [map_sum]
  simp only [act_mul h hi]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun r => act τ L r (C a * p))

end Septic.Price
