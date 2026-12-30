import Septic.MotionsFullImage

/-! Записка 61. §6. Доминантность сохраняется при переходе к меньшему полю констант и при вложении поля значений. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F k L M N : Type} [Field F] [Field k] [Field L] [Field M] [Field N]
    [Algebra F M] [Algebra F N] [Algebra F L] [Algebra L M] [Algebra L N]
    [IsScalarTower F L M] [IsScalarTower F L N] {n d : ℕ} {y : Fin n → M}

theorem FullImage.restrict [Algebra F k] [Algebra k M] [IsScalarTower F k M]
    (h : FullImage k y) : FullImage F y := by
  intro l b hb
  apply le_antisymm (chart_bound F hb)
  have he : #(Fin (n-2)) ≤ Algebra.trdeg k (adjoin k (Set.range (normed y l b))) := by
    rw [mk_fin,← cast_rank]
    exact (congrArg (Nat.cast : ℕ → Cardinal) (h l b hb)).ge
  obtain ⟨w,hw⟩ := select_coordinates he
  let D := adjoin F (Set.range (normed y l b))
  let v (i : Fin (n-2)) : D :=
    ⟨normed y l b (w i),subset_adjoin F _ (Set.mem_range_self _)⟩
  have hv : AlgebraicIndependent F v :=
    AlgebraicIndependent.of_comp D.val (hw.restrictScalars (algebraMap F k).injective)
  have hu := hv.cardinalMk_le_trdeg
  unfold D at hu
  rw [mk_fin,← cast_rank,Nat.cast_le] at hu
  exact hu

theorem full_map_iff (e : M →ₐ[F] N) :
    FullImage F (e ∘ y) ↔ FullImage F y := by
  constructor
  · intro h l b hb
    exact (mapped_chart e y l b).symm.trans (h l b (e.injective.ne hb))
  intro h l b hb
  exact (mapped_chart e y l b).trans (h l b (fun he => hb (congrArg e he)))

theorem full_power_map (e : M →ₐ[L] N) (x : Fin n → L) (z : Fin d → M) :
    FullImage F (combination (powerPlane d x) (Fin.cons 1 (e ∘ z))) ↔
      FullImage F (combination (powerPlane d x) (Fin.cons 1 z)) := by
  rw [← map_combination]
  exact full_map_iff (e.restrictScalars F)

end Septic.Motions
