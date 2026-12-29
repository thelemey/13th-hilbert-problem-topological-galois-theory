import Septic.ShortPoints
import Septic.FixedRates
import Septic.AxisMovement

/-! Записка 50. Фиксированная форма вынуждает фиксированную точку при действии A₇. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine InvariantForm Deformation
variable {W : WeierstrassCurve F} {d : Derivation F M M} {P : Points W M}

variable [IsAlgClosed F] [CharZero M] {A B : F}

theorem fixed_short_point (h : CurveField F M) (hg : gapGenus F M = 1) (hd : d ≠ 0)
    (ρ : A7 →* (M ≃ₐ[F] M)) {P : Points (shortW A B) M} (hp : rate d P ≠ 0)
    (hr : RegularForm d (rate d P))
    (hs : ∀ g, RegularForm d (rate d (Point.map (ρ g).toAlgHom P))) (g : A7) :
    Point.map (ρ g).toAlgHom P = P := by
  let Z (s : A7) := Point.map (ρ s).toAlgHom P - P
  have hz (s) : rate d (Z s) = 0 := by
    change logMap (fixed_short d A B) (Point.map (ρ s).toAlgHom P - P) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (fixed_rates h hg hd ρ hp hr hs s)
  have hfix (s t) : Point.map (ρ s).toAlgHom (Z t) = Z t :=
    Cubic.fixes (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F M))
      (fun hm => short_rate_ne h hd hm (hz t)) _
  have hh (s t : A7) : Point.map (ρ (s*t)).toAlgHom P =
      Point.map (ρ s).toAlgHom (Point.map (ρ t).toAlgHom P) := by
    rw [map_mul]
    cases P <;> rfl
  have he : Z 1 = 0 := by
    have hu : Point.map (ρ 1).toAlgHom P = P := by rw [map_one];cases P <;> rfl
    exact sub_eq_zero.mpr hu
  have hm (s t) : Z (s*t) = Z s + Z t := by
    rw [← hfix s t]
    unfold Z
    rw [map_sub,hh]
    abel
  exact sub_eq_zero.mp (show Z g = 0 from weight_one (fun r => Multiplicative.ofAdd (Z r))
    (congrArg Multiplicative.ofAdd he) (fun s t => congrArg Multiplicative.ofAdd (hm s t)) g)

end Septic.Descent
