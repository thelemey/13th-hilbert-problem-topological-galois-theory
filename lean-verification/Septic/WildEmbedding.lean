import Septic.WildSplitting

/-! Записка 56. §§3, 4. Продолжение вложений по образу образующего, в том числе в характеристике нуль. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField
open scoped Classical IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {b : K} {z : L}
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable {R : Type} [Field R] (hg : K⟮z⟯ = ⊤)
include hg

theorem step_ext {u v : L →+* R} (ha : ∀ a, u (algebraMap K L a) = v (algebraMap K L a))
    (hz : u z = v z) (x : L) : u x = v x := by
  have hx : x ∈ K⟮z⟯ := by rw [hg];trivial
  refine adjoin_induction K (p := fun b _ => u b = v b) ?_ ha ?_ ?_ ?_ hx
  · rintro a (rfl : a = z)
    exact hz
  · intro a b _ _ h₁ h₂
    rw [map_add,map_add,h₁,h₂]
  · intro a _ h₁
    rw [map_inv₀,map_inv₀,h₁]
  · intro a b _ _ h₁ h₂
    rw [map_mul,map_mul,h₁,h₂]

theorem step_embed (hm : minpoly K z = stepPoly b) (s : K →+* R)
    {y : R} (hy : y^17-y = s b) :
    ∃ j : L →+* R, (∀ a, j (algebraMap K L a) = s a) ∧ j z = y := by
  let e := (aeval z : K[X] →ₐ[K] L).toRingHom
  let f := eval₂RingHom s y
  have hi : IsIntegral K z := ⟨stepPoly b,step_monic _,hm ▸ minpoly.aeval K z⟩
  have he : Function.Surjective e := by
    intro x
    have hx : x ∈ K⟮z⟯.toSubalgebra := show x ∈ K⟮z⟯ by rw [hg];trivial
    rw [adjoin_simple_toSubalgebra_of_integral hi,Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  have hf : f (minpoly K z) = 0 := by
    rw [hm,stepPoly,map_sub,map_sub,map_pow]
    simp only [f,coe_eval₂RingHom,eval₂_X,eval₂_C]
    exact sub_eq_zero.mpr hy
  have hk : RingHom.ker e ≤ RingHom.ker f := by
    intro P hP
    obtain ⟨Q,rfl⟩ := minpoly.dvd K z (show aeval z P = 0 from hP)
    exact RingHom.mem_ker.mpr (by rw [map_mul,hf,zero_mul])
  let j := RingHom.liftOfSurjective e he (⟨f,hk⟩ : {r // RingHom.ker e ≤ RingHom.ker r})
  have hj (P : K[X]) : j (e P) = f P := by
    simp [j,RingHom.liftOfRightInverse_comp_apply]
  refine ⟨j,fun a => ?_,?_⟩
  · exact (congrArg j (aeval_C z a).symm).trans ((hj (C a)).trans (eval₂_C ..))
  · exact (congrArg j (aeval_X z).symm).trans ((hj X).trans (eval₂_X ..))

end Septic.Wild
