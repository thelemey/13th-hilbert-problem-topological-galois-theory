import Septic.NinetyHodgeIntertwine
import Septic.NinetyHodgeMetric

/-! Записка 52. §4. Определяющее равенство звезды на базисных клиньях для ориентации с объёмом −√7. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

theorem inner_formula (a b c : Label) (w : Exterior k) :
    inner3 k (basicWedge k a b c) w = components k w a b c -
      components k w a b 6 + components k w a c 6 - components k w b c 6 := by
  have he : inner3 k (basicWedge k a b c) =
      minorAt a b c - minorAt a b 6 + minorAt a c 6 - minorAt b c 6 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    exact inner_basic a b c v
  exact LinearMap.congr_fun he w

def dualTriple (a b c : Label) : Triple :=
  let v := rest a b c
  (v.1,v.2.1,v.2.2.1)

def Matches (a b c : Label) (t : Triple) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 6 ∧
  rest t.1 t.2.1 t.2.2 = (a,b,c,6) ∧
  -(orient a b c) * orient t.1 t.2.1 t.2.2 = 1

instance (a b c : Label) (t : Triple) : Decidable (Matches a b c t) := by
  unfold Matches
  infer_instance

theorem dual_correct : ∀ a b c : Label, a < b → b < c → c < 6 →
    Matches a b c (dualTriple a b c) := by
  decide +kernel

/-- Объём клина (eₐ−e₆) ∧ (eᵦ−e₆) ∧ (e꜀−e₆) ∧ w по дополнительному минору. -/
noncomputable def volumeAt (r : k) (a b c : Label) (w : Exterior k) :=
  let t := dualTriple a b c
  (-r) * (orient a b c : k) * components k w t.1 t.2.1 t.2.2

variable [CharZero k] {u r : k}

theorem defining_identity (hu : u^2 = -7) (hr : r^2 = 7) (w : Exterior k)
    (a b c : Label) (hab : a < b) (hbc : b < c) (hc : c < 6) :
    volumeAt r a b c (hodge hu r w) = inner3 k (basicWedge k a b c) w := by
  let t := dualTriple a b c
  obtain ⟨h₁,h₂,_,he,ho⟩ := dual_correct a b c hab hbc hc
  have hr' : r ≠ 0 := by intro hh; rw [hh] at hr; norm_num at hr
  have ho' : -(orient a b c : k) * (orient t.1 t.2.1 t.2.2 : k) = 1 := by exact_mod_cast ho
  have h := (unscaled_spec hu (exteriorEquiv k w)).1 _ _ _ h₁ h₂
  change starAt t.1 t.2.1 t.2.2 (components k w) = _ at h
  change -r * (orient a b c : k) *
    (exteriorEquiv k (hodge hu r w)).val t.1 t.2.1 t.2.2 = _
  rw [hodge_apply]
  change -r * (orient a b c : k) *
    (r⁻¹ * (unscaled hu (exteriorEquiv k w)).val t.1 t.2.1 t.2.2) = _
  rw [← h,inner_formula]
  have he' : rest t.1 t.2.1 t.2.2 = (a,b,c,6) := he
  simp only [starAt,LinearMap.coe_mk,AddHom.coe_mk,he']
  generalize components k w a b c - components k w a b 6 + components k w a c 6 -
    components k w b c 6 = d
  calc
    _ = r*r⁻¹ * (-(orient a b c : k) * (orient t.1 t.2.1 t.2.2 : k)) * d := by ring
    _ = d := by rw [mul_inv_cancel₀ hr',ho',one_mul,one_mul]

end Hodge

end Septic.Ninety
