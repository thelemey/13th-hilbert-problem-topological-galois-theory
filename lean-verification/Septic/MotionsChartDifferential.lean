import Septic.MotionsTangent

/-! Записка 61. §6. Дифференциал аффинной нормировки и ядро из сдвига и гомотетии. -/
namespace Septic.Motions
open Polynomial Module
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {x : Fin n → M} {f Q : M[X]} {D : Derivation k M M}
variable {i j : Fin n} {W : Type} [AddCommGroup W] [Module M W]

noncomputable def chartDifferential (x : Fin n → M) (i j : Fin n) :
    (Fin n → M) →ₗ[M] (Fin n → M) where
  toFun v l := ((v l - v i) - normed x i j l * (v j - v i))/(x j - x i)
  map_add' v w := by funext l;simp only [Pi.add_apply];ring
  map_smul' c v := by funext l;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem chart_differential (v : Fin n → M) (l : Fin n) :
    chartDifferential x i j v l =
      ((v l-v i)*(x j-x i) - (x l-x i)*(v j-v i))/(x j-x i)^2 := by
  change ((_ - _) - normed x i j l * (_ - _))/(_-_) = _
  rw [normed]
  by_cases h : x j - x i = 0
  · simp [h]
  field_simp

theorem chart_kernel (hj : x j ≠ x i) (v : Fin n → M) :
    chartDifferential x i j v = 0 ↔ ∃ α β, ∀ l, v l = α*x l + β := by
  have hn := sub_ne_zero.mpr hj
  constructor
  · intro h
    let a := (v j - v i)/(x j - x i)
    refine ⟨a,v i-a*x i,fun l => ?_⟩
    have hh := congrFun h l
    change ((v l - v i) - normed x i j l * (v j - v i))/(x j - x i) = 0 at hh
    have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right hn)
    rw [normed] at he
    unfold a
    linear_combination he
  rintro ⟨a,b,h⟩
  funext l
  rw [chart_differential,h,h,h]
  simp only [Pi.zero_apply]
  ring

end Septic.Motions
