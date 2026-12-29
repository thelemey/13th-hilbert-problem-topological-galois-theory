import Septic.CycleAction
import Septic.IsolatingCycle

/-! Записка 49, §7. Соответствие с ненулевой диагональю и нулевыми перекрёстными композициями. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F B C N M : Type} [Field F] [Field B] [Field C] [Field N] [Field M]
    [Algebra F B] [Algebra F C] [Algebra F N] [Algebra F M]
open ConstantCurve WeierstrassCurve Affine Deformation Density InvariantForm Twist
variable {ι : Type} {W : ι → WeierstrassCurve F}
variable {j : B →ₐ[F] C} {P : Family W C} {σ : C →ₐ[F] M} {i : ι}
variable [CharZero C] [CharZero B] [IsAlgClosed F]

theorem Isolates.separate [CharZero N]
    (hB : CurveField F B) (hC : CurveField F C) (hN : CurveField F N)
    (b : Transfer j) {τ : C →ₐ[F] N} {u : Cycles F C N} (hu : Isolates j P τ i u)
    {f : (k : ι) → Pic0 F C →+ (W k).toAffine.Point} (hf : ∀ k, Represents (P k) (f k)) :
    ∃ (g : Pic0 F C →+ Pic0 F C) (d : ℕ), 0 < d ∧
      (∀ z, b.push (g z) = 0) ∧ (∀ z, f i (g z) = d • f i z) ∧
      ∀ k, k ≠ i → ∀ z, f k (g z) = 0 := by
  let c := transfer hC hN τ
  let a := correspondence hC hN u
  have he : b.push.comp a = 0 := (correspond_restrict hC hN hB b u).trans
    (by rw [hu.1,map_zero])
  have hg : (f i).comp a = (f i).comp c.push := by
    have hh := correspond_point hC hN (hf i) u
    rw [hu.2.1] at hh
    exact hh.unique hN ((hf i).comp hN c)
  refine ⟨a.comp c.pull,c.degree,c.positive,?_,?_,?_⟩
  · intro z
    exact DFunLike.congr_fun he (c.pull z)
  · intro z
    change ((f i).comp a) (c.pull z) = _
    rw [hg,AddMonoidHom.comp_apply,c.formula,map_nsmul]
  intro k hk z
  have hh := correspond_point hC hN (hf k) u
  rw [hu.2.2 k hk] at hh
  exact DFunLike.congr_fun (hh.unique hN Represents.zero) (c.pull z)

theorem Isolates.column [CharZero M]
    (hB : CurveField F B) (hC : CurveField F C) (ht : Algebra.trdeg F M = 1)
    (b : Transfer j) {z : Cycles F C M} (hz : Isolates j P σ i z)
    {f : (k : ι) → Pic0 F C →+ (W k).toAffine.Point} (hf : ∀ k, Represents (P k) (f k))
    {l : (W i).toAffine.Point →+ Pic0 F C} {n : ℕ} (hn : 0 < n) (hl : ∀ t, f i (l t) = n • t) :
    ∃ (g : (W i).toAffine.Point →+ Pic0 F C) (d : ℕ), 0 < d ∧
      (∀ t, b.push (g t) = 0) ∧ (∀ t, f i (g t) = d • t) ∧
      ∀ k, k ≠ i → ∀ t, f k (g t) = 0 := by
  obtain ⟨D,hD,τ,u,hu⟩ := hz.descend hC ht
  obtain ⟨g,d,hd,h₀,h₁,h₂⟩ := hu.separate hB hC hD b hf
  refine ⟨g.comp l,d*n,mul_pos hd hn,fun t => h₀ (l t),?_,fun k hk t => h₂ k hk (l t)⟩
  intro t
  rw [AddMonoidHom.comp_apply,h₁,hl,mul_smul]

end Septic.Pic
