import Septic.RelationPencil
import Septic.CubicStep

/-! Записка 41, §8. Коэффициенты детерминантной кубики через
значения в нуле, единице, минус единице и старший коэффициент. -/
namespace Septic
open Polynomial

variable {E F : Type} [Field E] [Field F] [Algebra E F]

set_option maxHeartbeats 600000 in
theorem det_pencil (U V : Mat3 E) (t : E) :
    2 * (U+t • V).det = 2*V.det*t^3 +
      ((U+V).det+(U-V).det-2*U.det)*t^2 +
      ((U+V).det-(U-V).det-2*V.det)*t + 2*U.det := by
  simp only [Matrix.det_fin_three,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem cubic_root [IsAlgClosed F] (a b c : E) :
    ∃ t : F, t^3 + algebraMap E F a*t^2 + algebraMap E F b*t + algebraMap E F c = 0 := by
  let p := X^3 + C a * X^2 + C b * X + C c
  have hd : p.natDegree = 3 := by unfold p; compute_degree!
  have hn : p.degree ≠ 0 := by
    intro he
    rw [natDegree_eq_of_degree_eq_some he] at hd
    contradiction
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_aeval_eq_zero F p hn
  exact ⟨t,by simpa only [p,map_add,map_mul,map_pow,aeval_X,aeval_C] using ht⟩

theorem pencil_coefficients [CharZero E] (U V : Mat3 E) (hv : V.det ≠ 0) :
    ∃ a b c : E, ∀ (F : Type) [Field F] [Algebra E F] (t : F),
      t^3 + algebraMap E F a*t^2 + algebraMap E F b*t + algebraMap E F c = 0 →
      ((algebraMap E F).mapMatrix U + t • (algebraMap E F).mapMatrix V).det = 0 := by
  let D := 2*V.det
  let A := (U+V).det+(U-V).det-2*U.det
  let B := (U+V).det-(U-V).det-2*V.det
  let C := 2*U.det
  refine ⟨A/D,B/D,C/D,?_⟩
  intro F _ _ t ht
  let φ := algebraMap E F
  have hd : φ D ≠ 0 := (map_ne_zero φ).mpr (mul_ne_zero (by norm_num) hv)
  have he : φ D*t^3 + φ A*t^2 + φ B*t + φ C = 0 := by
    have hh := congrArg (φ D * ·) ht
    dsimp only [φ] at hh hd
    simp only [map_div₀,mul_add,← mul_assoc,mul_div_cancel₀ _ hd,mul_zero] at hh
    exact hh
  have h₂ : (2 : F) ≠ 0 := by
    have hn := (map_ne_zero φ).mpr (by norm_num : (2 : E) ≠ 0)
    rwa [map_ofNat] at hn
  apply mul_left_cancel₀ h₂
  rw [det_pencil,mul_zero]
  simpa only [D,A,B,C,φ,map_add,map_sub,map_mul,map_ofNat,RingHom.map_det] using he

end Septic
