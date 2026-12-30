import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Записка 62. §9. Коэффициенты замены трёх координат их m-ми степенями. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical
variable {k : Type} [Field k] {m : ℕ} {d e : Fin 3 →₀ ℕ} {f g : MvPowerSeries (Fin 3) k}

theorem power_subst (k : Type) [Field k] (hm : 0 < m) :
    HasSubst (fun i : Fin 3 => (X i : MvPowerSeries (Fin 3) k) ^ m) := by
  constructor
  · intro i
    rw [map_pow,constantCoeff_X,zero_pow hm.ne']
    exact ⟨1,pow_one _⟩
  exact fun _ => Set.toFinite _

noncomputable def powerMap (k : Type) [Field k] (hm : 0 < m) :
    MvPowerSeries (Fin 3) k →ₐ[k] MvPowerSeries (Fin 3) k :=
  substAlgHom (power_subst k hm)

theorem power_variable (k : Type) [Field k] (hm : 0 < m) (i : Fin 3) :
    powerMap k hm (X i) = (X i)^m := substAlgHom_X _ _

theorem power_monomial (k : Type) [Field k] (m : ℕ) (d : Fin 3 →₀ ℕ) :
    d.prod (fun i n => ((X i : MvPowerSeries (Fin 3) k)^m)^n) = monomial (m • d) 1 := by
  rw [monomial_one_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.smul_apply,smul_eq_mul,← pow_mul]

theorem power_index (hm : 0 < m) (h : m • d = m • e) : d = e := by
  ext i
  have he := DFunLike.congr_fun h i
  simp only [Finsupp.smul_apply,smul_eq_mul] at he
  exact Nat.eq_of_mul_eq_mul_left hm he

theorem power_coeff (hm : 0 < m) (f : MvPowerSeries (Fin 3) k) (d : Fin 3 →₀ ℕ) :
    coeff (m • d) (powerMap k hm f) = coeff d f := by
  rw [powerMap,substAlgHom_apply,coeff_subst (power_subst k hm),finsum_eq_single _ d]
  · rw [power_monomial,coeff_monomial_same,smul_eq_mul,mul_one]
  intro e he
  rw [power_monomial,coeff_monomial,if_neg (fun h => he (power_index hm h.symm)),smul_zero]

theorem power_other (hm : 0 < m) (f : MvPowerSeries (Fin 3) k)
    (he : ∀ d : Fin 3 →₀ ℕ, e ≠ m • d) : coeff e (powerMap k hm f) = 0 := by
  rw [powerMap,substAlgHom_apply,coeff_subst (power_subst k hm)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  rw [power_monomial,coeff_monomial,if_neg (he d),smul_zero]

theorem power_injective (k : Type) [Field k] (hm : 0 < m) :
    Function.Injective (powerMap k hm) := by
  intro f g h
  ext d
  rw [← power_coeff hm f,← power_coeff hm g,h]

end Septic.QuarticMotion
