import Septic.QuarticMotionDiskResidue
import Septic.QuarticMotionPowerOrder

/-! Записка 62. §9. Степенная замена на поле дробей и точное ограничение места. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {m : ℕ} {d e : Fin 3 →₀ ℕ} {f g : MvPowerSeries (Fin 3) k}

noncomputable def ramified (k : Type) [Field k] (hm : 0 < m) : LocalFrac k →+* LocalFrac k :=
  IsFractionRing.lift (g:=(intoLocal k).comp (powerMap k hm).toRingHom)
    ((IsFractionRing.injective _ _).comp (power_injective k hm))

theorem ramified_series (hm : 0 < m) (f : MvPowerSeries (Fin 3) k) :
    ramified k hm (intoLocal k f) = intoLocal k (powerMap k hm f) := by
  unfold ramified intoLocal
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem ramified_constant (hm : 0 < m) (c : k) :
    ramified k hm (intoLocal k (C c)) = intoLocal k (C c) := by
  rw [ramified_series,c_eq_algebraMap,AlgHom.commutes]

theorem ramified_coordinate (k : Type) [Field k] (hm : 0 < m) (i : Fin 3) :
    ramified k hm (intoLocal k (X i)) = intoLocal k (X i) ^ m := by
  rw [ramified_series,power_variable,map_pow]

theorem ramified_place (hm : 0 < m) (x : LocalFrac k) :
    ramified k hm x ∈ diskPlace k ↔ x ∈ diskPlace k := by
  obtain ⟨f,g,hg,rfl⟩ := IsFractionRing.div_surjective (A:=MvPowerSeries (Fin 3) k) x
  have hn := nonZeroDivisors.ne_zero hg
  have hh : powerMap k hm g ≠ 0 := (map_ne_zero_iff _ (power_injective k hm)).mpr hn
  change ramified k hm (intoLocal k f / intoLocal k g) ∈ (plane_general k).localOrder ↔
    intoLocal k f / intoLocal k g ∈ (plane_general k).localOrder
  rw [map_div₀,ramified_series,ramified_series,(plane_general k).order_iff hh,
    (plane_general k).order_iff hn,power_compare]

end Septic.QuarticMotion
