import Septic.HasseBound
import Septic.HasseWeightBounds
import Septic.HasseMonomialBasis
import Septic.HasseSystemAction

/-! Записка 55. §4. Для любой голоморфной формы координаты интерполяции — многочлены с носителями 1 ≤ j < 21 − вес. -/
namespace Septic.HasseWitt
open Finset Equiv IntermediateField Module Pic Frobenius
open scoped Classical IntermediateField WithZero
variable {M k : Type} [Field M] [Field k] [Algebra k M] [CharP k 17] [IsAlgClosed k]
    {z : Label → M} {t : M} (m : Cover k t z)
    (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))
open KaehlerDifferential
open scoped KaehlerDifferential
variable [CharP M 17] {w : Place k M} {d : Derivation k M M} (hd : d t = t)
    {ω : Ω[M⁄k]} (hw : Holomorphic ω)

namespace Interpolation

include m

omit [CharP M 17] in
theorem roots_bound (hv : 1 < w.val t) (i : Label) : w.val (z i) ≤ w.val t := by
  obtain ⟨_,hu,_⟩ := (m.infinite hv).2.2
  have he := finite_value (hu i)
  rw [w.val.map_div,div_le_iff₀ (zero_lt_one.trans hv),one_mul] at he
  exact he

include hd hw

theorem conjugate_bound (w : Place k M) (g : Perm Label) :
    w.val (σ g (d.liftKaehlerDifferential ω)) ≤ w.val (d (localParameter w.val)) := by
  have he := hw.action m.properties.1 (fullAction σ g)
  have hh := he d w.val w.property
  rw [action_evaluate m.properties.1 m.separating hd _ (full_fixes σ g)] at hh
  exact hh

include hσ

theorem coordinate_support (u : Index) :
    ∃ P : Polynomial k, Polynomial.aeval t P = coord σ z (d.liftKaehlerDifferential ω) u ∧
      P.support ⊆ Ico 1 (21 - weight u) := by
  letI := m.properties.2.1
  letI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  obtain ⟨a,ha⟩ := coord_mem σ z (d.liftKaehlerDifferential ω) u
  refine m.supported hd ?_ ?_ ?_
  · rw [← ha];exact a.property
  · intro w hv
    apply w.val.map_sum_le
    intro g _
    have hy (i) : w.val ((z ∘ g) i) ≤ 1 := finite_root (m.roots.roots (g i)) hv
    have hu := dual_bound hy u
    rw [one_pow] at hu
    rw [coord_summand σ hσ,map_mul]
    exact (mul_le_mul' (conjugate_bound m σ hd hw w g) hu).trans_eq (mul_one _)
  intro w hv
  rw [coord,div_eq_mul_inv,Finset.sum_mul]
  apply w.val.map_sum_le
  intro g _
  have hy (i) : w.val ((z ∘ g) i) ≤ w.val t := roots_bound m hv (g i)
  rw [coord_summand σ hσ,mul_assoc,← div_eq_mul_inv,map_mul,w.val.map_div,map_pow]
  exact (mul_le_mul' (conjugate_bound m σ hd hw w g)
    (div_le_one_of_le₀ (dual_bound hy u) zero_le')).trans_eq (mul_one _)

end Interpolation

end Septic.HasseWitt
