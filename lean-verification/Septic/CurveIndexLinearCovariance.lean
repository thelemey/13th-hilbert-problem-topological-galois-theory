import Septic.CurveIndexLinearInterpolation

/-! Записка 04. §7, лемма 4. Законы преобразования строк матрицы при действии группы. -/
namespace Septic.CurveIndex
open Finset Matrix Polynomial
open scoped Classical Matrix
variable {k E G I : Type} [Field k] [Field E] [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {R : G →* Matrix I I k} {u : E}

theorem row_covariant (σ : G →* (E ≃ₐ[k] E)) (R : G →* Matrix I I k)
    (u : E) (c : k) (s : G) (i j : I) :
    let V := evalFrame σ R u (algebraMap k E c)
    σ s (V i j) = ∑ l, V i l * algebraMap k E (R s l j) := by
  intro V
  simp only [V,frame_entry,map_sum,map_mul,(σ s).commutes,weight_fixed,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun l g =>
    (orbitWeightPoly σ u g).eval (algebraMap k E c) *
      algebraMap k E (R g⁻¹ i l) * algebraMap k E (R s l j))]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft s)]
  apply sum_congr rfl
  intro g _
  simp only [Equiv.coe_mulLeft,mul_assoc]
  rw [← mul_sum]
  have he : R (s*g)⁻¹ * R s = R g⁻¹ := by rw [← map_mul,_root_.mul_inv_rev,inv_mul_cancel_right]
  rw [← show ∑ l, algebraMap k E (R (s*g)⁻¹ i l) * algebraMap k E (R s l j) =
    algebraMap k E (R g⁻¹ i j) from by
      simpa only [Matrix.mul_apply,map_sum,map_mul] using
        congrArg (fun A : Matrix I I k => algebraMap k E (A i j)) he]

end Septic.CurveIndex
