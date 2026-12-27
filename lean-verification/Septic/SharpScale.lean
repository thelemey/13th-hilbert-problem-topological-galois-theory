import Septic.SharpSpecialization
import Septic.CurveModel

/-! Записка 41, §12. Устранение общего множителя коэффициентов
специализированной кубики в поле дробей. -/
namespace Septic.Sharp
open Polynomial

variable {k : Type} [Field k] [CharZero k]

theorem scaled_no_root {u : k[X]} (hu : u ≠ 0) (t : k[X]) :
    monicValue (u*second X) ((u*third X)*(u*lead X)) ((u*last X)*(u*lead X)^2) t ≠ 0 := by
  let L := FractionRing k[X]
  let φ := algebraMap k[X] L
  have hn := sharp_no_root (K := L) (RingHom.id k[X]) (a := lead X) (b := second X)
    (c := third X) (d := last X) rfl rfl rfl rfl (φ t/φ u)
  have he : φ u ≠ 0 := fun h =>
    hu ((IsFractionRing.injective k[X] L) (h.trans (map_zero φ).symm))
  intro hz
  have hh := congrArg φ hz
  rw [map_monicValue,map_zero] at hh
  apply mul_ne_zero (pow_ne_zero 3 he) hn
  rw [← rescale,mul_div_cancel₀ _ he]
  convert hh using 1
  simp only [φ,map_mul,map_pow,monicValue]
  ring

variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

theorem scaled_specialization (φ : R →+* k[X]) {a b c d : R} {u : k[X]} (hu : u ≠ 0)
    (ha : φ a = u*lead X) (hb : φ b = u*second X) (hc : φ c = u*third X)
    (hd : φ d = u*last X) (t : K) :
    monicValue (algebraMap R K b) (algebraMap R K (c*a)) (algebraMap R K (d*a^2)) t ≠ 0 := by
  intro h
  obtain ⟨z,hz⟩ := specialize_root φ h
  rw [map_mul,map_mul,map_pow,ha,hb,hc,hd] at hz
  exact scaled_no_root hu z hz

end Septic.Sharp
