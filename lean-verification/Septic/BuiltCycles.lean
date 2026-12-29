import Septic.ClassConstructions
import Septic.ClassSeparation

/-! Записка 49, §7. Геометрические операции, используемые для выделения одной координаты. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist
variable {ι : Type} {W : ι → WeierstrassCurve F}
variable {j : B →ₐ[F] C} {P : Family W C} {σ : C →ₐ[F] M} {i : ι}
variable [CharZero C] [CharZero B] [IsAlgClosed F]

theorem built_correspondence [CharZero N] (hC : CurveField F C) (hN : CurveField F N)
    (u : Cycles F C N) : Built F (correspondence hC hN u) := by
  refine FreeAbelianGroup.induction_on u ?_ ?_ ?_ ?_
  · rw [map_zero]; exact .zero
  · intro j
    rw [correspondence,FreeAbelianGroup.lift_apply_of]
    exact .push hC hN j
  · intro j hj
    rw [map_neg]
    exact hj.neg
  intro a b ha hb
  rw [map_add]
  exact ha.add hb

theorem Isolates.built_column [CharZero M]
    (hB : CurveField F B) (hC : CurveField F C) (ht : Algebra.trdeg F M = 1)
    (b : Transfer j) {z : Cycles F C M} (hz : Isolates j P σ i z)
    {f : (k : ι) → Pic0 F C →+ (W k).toAffine.Point} (hf : ∀ k, Represents (P k) (f k))
    {l : (W i).toAffine.Point →+ Pic0 F C} (hl' : Built F l)
    {n : ℕ} (hn : 0 < n) (hl : ∀ t, f i (l t) = n • t) :
    ∃ (g : (W i).toAffine.Point →+ Pic0 F C) (d : ℕ), Built F g ∧ 0 < d ∧
      (∀ t, b.push (g t) = 0) ∧ (∀ t, f i (g t) = d • t) ∧
      ∀ k, k ≠ i → ∀ t, f k (g t) = 0 := by
  obtain ⟨D,hD,τ,u,hu⟩ := hz.descend hC ht
  let c := transfer hC hD τ
  let a := correspondence hC hD u
  have he : b.push.comp a = 0 := (correspond_restrict hC hD hB b u).trans
    (by rw [hu.1,map_zero])
  have hg : (f i).comp a = (f i).comp c.push := by
    have hh := correspond_point hC hD (hf i) u
    rw [hu.2.1] at hh
    exact hh.unique hD ((hf i).comp hD c)
  have ha := built_correspondence hC hD u
  refine ⟨a.comp (c.pull.comp l),c.degree*n,ha.comp ((Built.pull hC hD τ).comp hl'),
    mul_pos c.positive hn,?_,?_,?_⟩
  · exact fun t => DFunLike.congr_fun he (c.pull (l t))
  · intro t
    change ((f i).comp a) (c.pull (l t)) = _
    rw [hg,AddMonoidHom.comp_apply,c.formula,map_nsmul,hl,mul_smul]
  intro k hk t
  have hh := correspond_point hC hD (hf k) u
  rw [hu.2.2 k hk] at hh
  exact DFunLike.congr_fun (hh.unique hD Represents.zero) (c.pull (l t))

end Septic.Pic
