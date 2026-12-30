import Septic.QuarticMotionCotangent

/-! Записка 62. §9. Обнаружение квадрата идеала точки всеми касательными векторами. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {e : R →ₐ[k] k} {a : R}

theorem square_of_tangents (ha : e a = 0)
    (ht : ∀ D : R →ₗ[k] k, AtPoint e D → D a = 0) : a ∈ RingHom.ker e ^ 2 := by
  let J := RingHom.ker e ^ 2
  by_contra hn
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p:=J.restrictScalars k) (x:=a) hn (by infer_instance)
  have hz (y : R) (hy : y ∈ J) : f y = 0 := by
    have hu : f y ∈ (J.restrictScalars k).map f := Submodule.mem_map_of_mem hy
    rw [he] at hu
    exact hu
  let G := f - f 1 • e.toLinearMap
  have hg (z : R) : G z = f z - f 1 * e z := rfl
  have hd : AtPoint e G := by
    intro x y
    have hu := hz _ (show (x - algebraMap k R (e x)) * (y - algebraMap k R (e y)) ∈ J from by
      unfold J
      rw [pow_two]
      exact Ideal.mul_mem_mul (center_in_kernel e x) (center_in_kernel e y))
    simp only [sub_mul,mul_sub,map_sub,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,map_smul,smul_eq_mul] at hu
    rw [hg,hg,hg,map_mul e]
    linear_combination hu
  exact hf (by simpa only [hg,ha,mul_zero,sub_zero] using ht G hd)

end Septic.QuarticMotion
