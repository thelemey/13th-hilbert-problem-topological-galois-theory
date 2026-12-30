import Septic.QuarticMotionUniform
import Septic.QuarticMotionCotangent
import Septic.QuarticMotionParameterFactor

/-! Записка 62. §8. Критерий униформизатора из линейной части системы уравнений. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

variable {A : Subalgebra K M} {e : A →ₐ[K] K} {H : A}

theorem point_initial [IsNoetherianRing A] (hh : H ≠ 0) (h₀ : e H = 0)
    (ht : ∀ D : A →ₗ[K] K, AtPoint e D → D H = 0 → ∀ x, D x = 0)
    (hr : ∀ x : A, Reduces V (x : M) (ρ (e x))) {X : A} (hx : X ≠ 0) :
    ∃ n a, InitialForm ρ (H : M) (X : M) n a := by
  have hp : RingHom.ker e ≠ ⊤ := by
    intro he
    have hu : (1:A) ∈ RingHom.ker e := by rw [he];trivial
    exact one_ne_zero ((map_one e).symm.trans (RingHom.mem_ker.mp hu))
  obtain ⟨q,n,b,hq,hb,hu⟩ := cotangent_factor hh (RingHom.mem_ker.mpr h₀) hp
    (tangent_criterion h₀ ht) hx
  have he : e q = 1 := by
    have hz := RingHom.mem_ker.mp hq
    rwa [map_sub,map_one,sub_eq_zero] at hz
  have hq' := hr q
  rw [he,map_one] at hq'
  have hn := hq'.ne_zero one_ne_zero
  have hm := (hr b).div (hq'.pow n) (by rw [one_pow];exact one_ne_zero)
  rw [one_pow,div_one] at hm
  refine ⟨n,e b,fun h => hb (RingHom.mem_ker.mpr h),_,hm,?_⟩
  have hc : (q:M)^n * (X:M) = (H:M)^n * (b:M) := congrArg Subtype.val hu
  rw [zpow_natCast,← mul_div_assoc,← hc,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

theorem uniform_at_point [IsNoetherianRing (Algebra.adjoin K s)]
    (e : Algebra.adjoin K s →ₐ[K] K) (H : Algebra.adjoin K s)
    (hh : H ≠ 0) (h₀ : e H = 0)
    (ht : ∀ D : Algebra.adjoin K s →ₗ[K] K, AtPoint e D → D H = 0 → ∀ x, D x = 0)
    (hr : ∀ x : Algebra.adjoin K s, Reduces V (x : M) (ρ (e x))) :
    Uniform ρ (H : M) (adjoin K s) := by
  have hn : (H:M) ≠ 0 := fun h => hh (Subtype.ext h)
  have hc := hr H
  rw [h₀,map_zero] at hc
  refine uniform_of_algebra hn hc ?_ H.property ?_
  · intro a
    have he := hr (algebraMap K (Algebra.adjoin K s) a)
    rw [e.commutes,Algebra.algebraMap_self,RingHom.id_apply] at he
    exact he
  intro x hx hn
  exact point_initial hh h₀ ht hr (X:=⟨x,hx⟩) (fun h => hn (congrArg Subtype.val h))

end Septic.QuarticMotion
