import Septic.TrivialWeight
import Septic.RateCoefficient

/-! Записка 50. При действии A₇ сопряжённые регулярные формы dx/y на кривой рода один совпадают. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine InvariantForm Deformation
variable {W : WeierstrassCurve F} {d : Derivation F M M} {P : Points W M}

variable [IsAlgClosed F] [CharZero M]

theorem fixed_rates (h : CurveField F M) (hg : gapGenus F M = 1) (hd : d ≠ 0)
    (ρ : A7 →* (M ≃ₐ[F] M)) (hp : rate d P ≠ 0) (hr : RegularForm d (rate d P))
    (hs : ∀ g, RegularForm d (rate d (Point.map (ρ g).toAlgHom P))) (g : A7) :
    rate d (Point.map (ρ g).toAlgHom P) = rate d P := by
  choose a ha using fun s => form_multiple h hg hd hr hp (hs s)
  let j := algebraMap F M
  have hh (s t : A7) : Point.map (ρ (s*t)).toAlgHom P =
      Point.map (ρ s).toAlgHom (Point.map (ρ t).toAlgHom P) := by
    rw [map_mul]
    cases P <;> rfl
  have he : a 1 = 1 := by
    have hu : Point.map (ρ 1).toAlgHom P = P := by rw [map_one];cases P <;> rfl
    apply j.injective
    apply mul_right_cancel₀ hp
    rw [map_one,one_mul]
    exact (ha 1).symm.trans (congrArg (rate d) hu)
  have hm (s t : A7) : a (s*t) = a s * a t := by
    obtain ⟨c,hc⟩ := derivative_multiple h hd (ρ s)
    apply (algebraMap F M).injective
    apply mul_right_cancel₀ hp
    have hb := map_rate d (ρ s).toAlgHom c hc P
    rw [← ha,hh,map_rate d (ρ s).toAlgHom c hc,ha t,map_mul,AlgHom.commutes,
      mul_left_comm,← hb,ha s,map_mul]
    ring
  rw [ha,weight_one a he hm,map_one,one_mul]

end Septic.Descent
