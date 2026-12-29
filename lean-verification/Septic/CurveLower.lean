import Septic.RegularLift
import Septic.CombinedGenus

/-! Записка 49, §7. Сумма нижней границы от орбиты точек
и числа независимых регулярных форм в подполе. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

variable {K : IntermediateField F M}

theorem extend_curve_derivation {L K : Type} [Field L] [Field K] [Algebra F L] [Algebra F K]
    [CharZero F] [CharZero L] (hL : CurveField F L) (hK : CurveField F K)
    (j : L →ₐ[F] K) (d : Derivation F L L) :
    ∃ D : Derivation F K K, ∀ b, D (j b) = j (d b) := by
  letI : Algebra L K := j.toRingHom.toAlgebra
  letI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  letI : Algebra.IsAlgebraic L K := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hh := add_le_add (le_refl (Algebra.trdeg F L)) (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [trdeg_add_eq,hK.trdeg,hL.trdeg] at hh
    norm_num at hh
  exact extend_algebraic (M := K) d

variable [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M] [Fintype ι]

theorem add_forms (ht : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hL : CurveField F L)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    (h : ∀ i, NoPointOver (W i) L) {X : Family W M} (hg : Generates X)
    (hK : CurveField F K) (hk : pointField X ≤ K) (hl : L ≤ K)
    {d : Derivation F L L} {z : L} (hz : Transcendental F z) (hd : d z = 1)
    {α : Type} [Fintype α] {b : α → L}
    (hr : ∀ j, RegularForm d (b j)) (hi : LinearIndependent F b) :
    Fintype.card ι + Fintype.card α ≤ gapGenus F K := by
  let j := inclusion hl
  obtain ⟨D,hD⟩ := extend_curve_derivation hL hK j d
  have hn : d ≠ 0 := by intro h0; rw [h0,Derivation.zero_apply] at hd; exact zero_ne_one hd
  have hu : Transcendental F (z:M) := fun h => hz ((isAlgebraic_algHom_iff L.val L.val.injective).mp h)
  have he : D (j z) = 1 := by rw [hD,hd,map_one]
  have hh (i) : RegularForm D (j (b i)) := (hr i).pullback hL hK j hn hD
  exact combined_genus ht hf hL hu z.property hw h hg hK hk (z := j z) rfl he
    (b := j ∘ b) (fun i => (b i).property) hh
    (hi.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr j.injective))

end Septic.ConstantCurve
