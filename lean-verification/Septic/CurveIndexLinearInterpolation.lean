import Septic.CurveIndexLinearWeights

/-! Записка 04. §7, лемма 4. Обратимость интерполяционной матрицы в точке орбиты. -/
namespace Septic.CurveIndex
open Finset Matrix Polynomial
open scoped Classical Matrix
variable {k E G I : Type} [Field k] [Field E] [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {R : G →* Matrix I I k} {u : E}

noncomputable def polyFrame (σ : G →* (E ≃ₐ[k] E)) (R : G →* Matrix I I k)
    (u : E) : Matrix I I E[X] :=
  Matrix.of fun i j => ∑ g, orbitWeightPoly σ u g * C (algebraMap k E (R g⁻¹ i j))

noncomputable def evalFrame (σ : G →* (E ≃ₐ[k] E)) (R : G →* Matrix I I k)
    (u c : E) : Matrix I I E := (evalRingHom c).mapMatrix (polyFrame σ R u)

theorem frame_entry (σ : G →* (E ≃ₐ[k] E)) (R : G →* Matrix I I k)
    (u c : E) (i j) : evalFrame σ R u c i j =
      ∑ g, (orbitWeightPoly σ u g).eval c * algebraMap k E (R g⁻¹ i j) := by
  change (evalRingHom c) (∑ g, orbitWeightPoly σ u g * C (algebraMap k E (R g⁻¹ i j))) = _
  rw [map_sum]
  simp

theorem at_orbit (σ : G →* (E ≃ₐ[k] E)) (R : G →* Matrix I I k) (u : E) :
    evalFrame σ R u u = (orbitWeightPoly σ u 1).eval u • (1 : Matrix I I E) := by
  ext i j
  rw [frame_entry,sum_eq_single_of_mem 1 (mem_univ _)]
  · by_cases h : i = j <;> simp [h]
  intro g _ hg
  rw [weight_zero σ u hg,zero_mul]

theorem frame_polynomial_ne (hi : Function.Injective (fun g => σ g u))
    (R : G →* Matrix I I k) : (polyFrame σ R u).det ≠ 0 := by
  intro he
  have hh : (evalFrame σ R u u).det = 0 := by
    rw [evalFrame,← RingHom.map_det,he,map_zero]
  rw [at_orbit,Matrix.det_smul,Matrix.det_one,mul_one] at hh
  exact pow_ne_zero _ (weight_nonzero hi) hh

end Septic.CurveIndex
