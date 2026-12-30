import Septic.QuarticMotionLinearDerivation

/-! Записка 62. §9. Три параметра с заданными линейными частями из инъективности касательной карты. -/
namespace Septic.QuarticMotion
open MvPowerSeries
open scoped Classical ENat
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {τ : R →ₐ[k] MvPowerSeries (Fin 3) k} {e : R →ₐ[k] k}
  {l : MvPolynomial (Fin 3) k →ₐ[k] R} {n : ℕ} {a b : R}

noncomputable def linearRow (τ : R →ₐ[k] MvPowerSeries (Fin 3) k) :
    R →ₗ[k] (Fin 3 → k) := LinearMap.pi (axisTangent τ)

theorem functional_row (f : (Fin 3 → k) →ₗ[k] k) (a : R) :
    f (linearRow τ a) = tangentImage τ (fun i => f (Pi.single i 1)) a := by
  have he : linearRow τ a = ∑ i, linearRow τ a i • (Pi.single i 1 : Fin 3 → k) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Ne.symm h]
    simp
  rw [he,map_sum,tangentImage_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem independent_parameters (hc : ∀ a, constantCoeff (τ a) = e a)
    (ht : Function.Injective (tangentImage τ)) :
    ∃ q : Fin 3 → R, (∀ i, e (q i) = 0) ∧ ∀ v i, tangentImage τ v (q i) = v i := by
  have hs (i : Fin 3) : (Pi.single i 1 : Fin 3 → k) ∈ LinearMap.range (linearRow τ) := by
    by_contra hn
    obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn (by infer_instance)
    let v : Fin 3 → k := fun j => f (Pi.single j 1)
    have hz : tangentImage τ v = tangentImage τ 0 := by
      rw [map_zero]
      apply LinearMap.ext
      intro a
      rw [show v = fun j => f (Pi.single j 1) from rfl,← functional_row]
      have hv : f (linearRow τ a) ∈ (LinearMap.range (linearRow τ)).map f :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
      rw [he] at hv
      exact hv
    exact hf (congrFun (ht hz) i)
  choose q hq using fun i => LinearMap.mem_range.mp (hs i)
  refine ⟨fun i => q i - algebraMap k R (e (q i)),fun i =>
    RingHom.mem_ker.mp (center_in_kernel _ _),fun v i => ?_⟩
  rw [map_sub,(tangentImage_at hc v).constant,sub_zero,tangentImage_apply]
  change ∑ j, v j * linearRow τ (q i) j = _
  rw [hq]
  simp [Pi.single_apply]

end Septic.QuarticMotion
