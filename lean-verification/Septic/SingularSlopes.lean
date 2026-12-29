import Septic.ArrowIntersection
import Septic.CubicTargets

/-! Записка 50. Лемма 2. Смешанный коэффициент определителя равен косому произведению двух векторов. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {z w : Label → M} {L R : Fin 3 → Vec M} {B C : Presentation M}

def Singular (t u : Label → M) : Prop :=
  ∀ A ∈ LinearMap.ker (conditions t u), determinant A = 0

set_option maxHeartbeats 1500000 in
theorem slope_meet (B C : Presentation M) : slope B.matrix C.matrix =
    area (meet B.l C.l) (meet B.r C.r) := by
  simp [slope,determinant,normal,Presentation.matrix,meet,area]
  ring

theorem Singular.cross [CharZero M] (h : Singular t u) (hb : B.Through t u) (hc : C.Through t u) :
    area (meet B.l C.l) (meet B.r C.r) = 0 := by
  have he (z : M) : (cubic B.matrix C.matrix).eval z = 0 := by
    rw [cubic_eval]
    apply h
    apply LinearMap.mem_ker.mpr
    funext i
    rw [conditions_eval,atPair_member,hb.points,hc.points,mul_zero,add_zero]
    rfl
  have hp := he 1
  have hn := he (-1)
  simp only [cubic,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Presentation.determinant_zero] at hp hn
  rw [← slope_meet]
  apply mul_left_cancel₀ (two_ne_zero : (2:M) ≠ 0)
  linear_combination hp - hn

theorem parallel {x y : Vec M} (hx : x ≠ 0) (hy : y ≠ 0) (h : area x y = 0) :
    ∃ c : M, c ≠ 0 ∧ y = c • x := by
  suffices hh : ∃ c : M, y = c • x by
    obtain ⟨c,hc⟩ := hh
    exact ⟨c,fun hz => hy (by rw [hc,hz,zero_smul]),hc⟩
  unfold area at h
  by_cases hn : x.1 = 0
  · have hm : x.2 ≠ 0 := fun he => hx (Prod.ext hn he)
    refine ⟨y.2/x.2,Prod.ext ?_ (div_mul_cancel₀ _ hm).symm⟩
    change y.1 = y.2/x.2*x.1
    rw [hn,mul_zero]
    exact (mul_eq_zero.mp (show x.2*y.1 = 0 by simpa [hn] using h)).resolve_left hm
  refine ⟨y.1/x.1,Prod.ext (div_mul_cancel₀ _ hn).symm ?_⟩
  change y.2 = y.1/x.1*x.2
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  linear_combination h

end Septic.Descent
