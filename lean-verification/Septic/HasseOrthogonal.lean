import Septic.HasseSystemAction
import Septic.HasseIntegral
import Septic.HasseDirect
import Septic.HasseEquivariance

/-! Записка 55. §§3–5. Все симметрические и знаковые свёртки исчезают по критерию двух матриц. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv
open scoped Classical
variable {M : Type} [Field M] {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}
    {ρ : Perm Label →* (M ≃ₐ[k] M)} {W : Label → Label → M}
open KaehlerDifferential IntermediateField
open scoped KaehlerDifferential IntermediateField
variable [CharP M 17] [IsAlgClosed k] {t : M} {z : Label → M} (h : CurveField k M)
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M))
variable [CharP k 17] (m : Cover k t z)
    (hp : ∀ g i, σ g (z i) = z (g i)) {four : Bool}

include m hp

omit [CharP M 17] in
theorem Cover.rational_contraction (hw : Equivariant (fullAction σ) W four)
    (I : Parts four) : HasseWitt.contraction W four (columns z I) ∈ k⟮t⟯ := by
  letI := m.properties.2.1
  letI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=k⟮t⟯)
    (HasseWitt.contraction W four (columns z I))).mpr (by
      intro g
      obtain ⟨u,rfl⟩ := σ.surjective g
      exact contraction_fixed hw u (hp u) I)
  rw [← hx]
  exact x.property

theorem Cover.orthogonal (hd : d t = t) (hb : Frobenius.Balanced W) (hk : InKernel d W)
    (hw : Equivariant (fullAction σ) W four) : HasseWitt.contraction W four = 0 := by
  refine m.test_zero hd ?_ (contraction_regular hk.regular four) (contraction_exact hk.exact four)
    (m.rational_contraction σ hp hw)
  cases four
  · exact direct_constants hb
  · exact complement_constants W

theorem Cover.anti (hd : d t = t) (hb : Frobenius.Balanced W) (hk : InKernel d W)
    (he : ∀ g : A7, ∀ i j, fullAction σ g.val (W i j) = W (g • i) (g • j)) :
    Equivariant (fullAction σ) W true := by
  let ρ := fullAction σ
  let Z := transport ρ W flip
  have hb' := balanced_add hb (balanced_transport hb ρ flip)
  have hk' := hk.add (transport_kernel m.properties.1 m.separating hd hk flip (full_fixes σ flip))
  have hh : Equivariant ρ (W+Z) false := by
    intro g i j
    have hu := congrFun (congrFun (symmetric_sum he g) (g i)) (g j)
    change ρ g ((W+Z) (g⁻¹ (g i)) (g⁻¹ (g j))) = (W+Z) (g i) (g j) at hu
    simp only [Perm.inv_apply_self] at hu
    rw [hu,characterSign,if_neg (by decide),one_mul]
  have hz : W+Z = 0 := direct_injective hb' (m.orthogonal σ hp hd hb' hk' hh)
  have hZ : Z = -W := eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hz)
  intro g i j
  have hT : transport ρ W g = if g.sign = 1 then W else -W := by
    rcases Int.units_eq_one_or g.sign with hg|hg
    · rw [if_pos hg];exact transport_even he g hg
    rw [if_neg (by rw [hg];decide)]
    exact (transport_odd he g hg).trans hZ
  have hu := congrFun (congrFun hT (g i)) (g j)
  change ρ g (W (g⁻¹ (g i)) (g⁻¹ (g j))) = _ at hu
  simp only [Perm.inv_apply_self] at hu
  rw [hu]
  rcases Int.units_eq_one_or g.sign with hg|hg <;> simp [characterSign,hg]

end Septic.HasseWitt
