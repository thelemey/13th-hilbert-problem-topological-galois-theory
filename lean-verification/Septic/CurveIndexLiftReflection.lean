import Septic.CurveIndexLiftRescale

/-! Записка 04. §2, лемма 3. Выбор масштаба поворота по квадрату отражения. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}
variable {x y : G} {d : ℕ}

theorem HasMultiplier.reflection [IsAlgClosed k] (ha : HasMultiplier A c)
    (ht : Represents A y T) (he : (y*x)^2 = 1) :
    ∃ R, Represents A x R ∧ (T*R)^2 = 1 := by
  have hh := ha.rep_pow (ha.rep_mul ht (represents_self A x)) 2
  rw [he] at hh
  obtain ⟨a,hu⟩ := ha.rep_one.compare hh
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_eq_mul_self (a : k)
  have hn : z ≠ 0 := by
    intro h
    exact a.ne_zero (by rw [hz,h,mul_zero])
  let R := (A x).trans (LinearEquiv.smulOfUnit (Units.mk0 z hn))
  refine ⟨R,(represents_self A x).adjust _,?_⟩
  apply LinearEquiv.ext
  intro v
  have hw (w : V) : (T*R) w = z • (T*A x) w := map_smul T z (A x w)
  rw [pow_two,LinearEquiv.mul_apply,hw,hw,map_smul,smul_smul,← hz,
    ← LinearEquiv.mul_apply,← pow_two]
  exact (hu v).symm

end Septic.CurveIndex
