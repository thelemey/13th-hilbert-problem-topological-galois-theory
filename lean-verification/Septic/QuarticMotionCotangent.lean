import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-! Записка 62. §8. Критерий порождения по касательным векторам со значениями в поле точки. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {e : A →ₐ[K] K} {D : A →ₗ[K] K} {h : A}

def AtPoint (e : A →ₐ[K] K) (D : A →ₗ[K] K) :=
  ∀ x y, D (x*y) = e x * D y + e y * D x

theorem AtPoint.one (hd : AtPoint e D) : D 1 = 0 := by
  have he := hd 1 1
  rw [one_mul,map_one e,one_mul,one_mul] at he
  linear_combination -he

theorem AtPoint.constant (hd : AtPoint e D) (a : K) : D (algebraMap K A a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,hd.one,smul_zero]

theorem center_in_kernel (e : A →ₐ[K] K) (x : A) :
    x - algebraMap K A (e x) ∈ RingHom.ker e :=
  RingHom.mem_ker.mpr (by rw [map_sub,e.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self])

theorem tangent_criterion (hh : e h = 0)
    (ht : ∀ D : A →ₗ[K] K, AtPoint e D → D h = 0 → ∀ x, D x = 0) :
    RingHom.ker e ≤ Ideal.span {h} ⊔ RingHom.ker e • RingHom.ker e := by
  let I := RingHom.ker e
  let J : Ideal A := Ideal.span {h} ⊔ I • I
  intro x hx
  by_contra hn
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p:=J.restrictScalars K) (x:=x) hn (by infer_instance)
  have hz (y : A) (hy : y ∈ J) : f y = 0 := by
    have hu : f y ∈ (J.restrictScalars K).map f := Submodule.mem_map_of_mem hy
    rw [he] at hu
    exact hu
  let G := f - f 1 • e.toLinearMap
  have hg (z : A) : G z = f z - f 1 * e z := rfl
  have hd : AtPoint e G := by
    intro a b
    have hu := hz _ (show (a - algebraMap K A (e a)) * (b - algebraMap K A (e b)) ∈ J from
      (show I • I ≤ J from le_sup_right) (Ideal.mul_mem_mul (center_in_kernel e a) (center_in_kernel e b)))
    simp only [sub_mul,mul_sub,map_sub,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,map_smul,smul_eq_mul] at hu
    rw [hg,hg,hg,map_mul e]
    linear_combination hu
  have hs : G h = 0 := by
    rw [hg,hh,mul_zero,sub_zero]
    exact hz h ((show Ideal.span {h} ≤ J from le_sup_left) (Ideal.subset_span (Set.mem_singleton _)))
  exact hf (by simpa only [hg,RingHom.mem_ker.mp hx,mul_zero,sub_zero] using ht G hd hs x)

end Septic.QuarticMotion
