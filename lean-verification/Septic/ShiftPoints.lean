import Septic.ShiftLift
import Septic.ShiftConstants
import Septic.FieldOfPoints
import Septic.SeparateModels

/-! Записка 49, §7. Перенос непостоянной точки со сдвигом
модуля внутри того же поля функций постоянной кривой. -/
namespace Septic.ConstantCurve
open IntermediateField Deformation
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {p q : M} {D : IntermediateField k M} [CharZero k] [IsAlgClosed M]

open WeierstrassCurve Affine Twist Density InvariantForm Cubic
variable {x y : M}

omit [CharZero k] [CharZero M] [IsAlgClosed M] in
theorem preserve_join {F D : IntermediateField k M}
    (σ : M ≃ₐ[k] M) (hF : ∀ x ∈ F, σ x ∈ F) (hD : ∀ x ∈ D, σ x = x) :
    ∀ x ∈ adjoin F (D : Set M), σ x ∈ adjoin F (D : Set M) := by
  let L := adjoin F (D : Set M)
  intro x hx
  refine adjoin_induction F (p := fun z _ => σ z ∈ L) ?_ ?_ ?_ ?_ ?_ hx
  · intro z hz
    rw [hD z hz]
    exact subset_adjoin _ _ hz
  · intro c
    exact L.algebraMap_mem (⟨_,hF _ c.property⟩ : F)
  · intro a b _ _ ha hb; rw [map_add]; exact L.add_mem ha hb
  · intro a _ ha; rw [map_inv₀]; exact L.inv_mem ha
  · intro a b _ _ ha hb; rw [map_mul]; exact L.mul_mem ha hb

theorem shift_points (hi : AlgebraicIndependent k ![p,q])
    (hi' : AlgebraicIndependent D ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hx : Transcendental (pairBase k p q) x)
    (hr : x ∈ adjoin (pairBase k p q) (D : Set M))
    (hs : y ∈ adjoin (pairBase k p q) (D : Set M)) (he : OnModel p x y) (i : ℕ) :
    let F := pairBase k p q
    let L := adjoin F (D : Set M)
    ∃ (a : F) (P : Points (model a) M), (a:M) = shifted p q i ∧
      Moves F P ∧ abscissa P ∈ L ∧ ordinate P ∈ L := by
  intro F L
  obtain ⟨σ,hp,hq,hD⟩ := shift_lift hi' hd hm i
  obtain ⟨hF,hF'⟩ := shift_constants hi hm i σ hp hq
  have hh := preserve_join σ hF hD
  have ht : Transcendental F (σ x) := by
    intro ht
    obtain ⟨_,_,hf⟩ := pair_fiber hi hm
    obtain ⟨z,hz⟩ := mem_bot.mp (hf ▸ (mem_algebraicClosure_iff.mpr ht))
    have hu : x ∈ F := by
      have ha := hF' _ z.property
      rw [show (z:M) = σ x from hz,σ.symm_apply_apply] at ha
      exact ha
    exact hx (isAlgebraic_algebraMap (⟨x,hu⟩ : F))
  let a : F := ⟨σ p,hF _ (in_pair k p q).1⟩
  have ht' : Transcendental k (a:M) := by
    change Transcendental k (σ p)
    rw [hp]
    exact (shift_independent hi (show i ≠ i+1 by omega)).transcendental 0
  have h₀ : a ≠ 0 := by intro hz; rw [hz] at ht'; exact ht' isAlgebraic_zero
  have h₁ : a ≠ 1728 := by intro hz; rw [hz] at ht'; exact ht' (isAlgebraic_nat _)
  letI := model_elliptic h₀ h₁
  have hu : ((model a).baseChange M).toAffine.Nonsingular (σ x) (σ y) := by
    rw [← equation_iff_nonsingular,equation_iff]
    unfold OnModel at he
    have hv := congrArg σ he
    simp only [map_add,map_pow,map_mul,map_div₀,map_sub,map_ofNat] at hv
    simpa [model,short,baseChange,WeierstrassCurve.map,toAffine,map_ofNat,
      show algebraMap F M a = σ p from rfl] using hv
  exact ⟨a,Point.some hu,hp,⟨σ x,rfl,ht⟩,hh _ hr,hh _ hs⟩

end Septic.ConstantCurve
