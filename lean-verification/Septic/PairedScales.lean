import Septic.PairedChoices

/-! Записка 51. Две нормировки после выбора прообраза единицы. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {z : F}

abbrev FullData (F : Type) := (Fin 4 × Fin 4 → F) × F

def full (B : Frame F) (s : F) : FullData F :=
  (projectiveData (entries B),(s^2)⁻¹)

def direct (B : Frame F) (z u : F) : FullData F :=
  (projectiveData ![B.a,B.b,z*B.c,z*B.e],(u^2/z^2)⁻¹)

def reciprocal (B : Frame F) (z u : F) : FullData F :=
  (projectiveData ![z*B.c,z*B.e,B.a,B.b],(z^2/u^2)⁻¹)

theorem direct_scale (hz : z ≠ 0) (he : pre B z = pre G 1) (hu : duo B u = duo G t)
    (hb : (transition G B).b = 0) (hc : (transition G B).c = 0) :
    full G t = direct B z u := by
  let T := transition G B
  have hn : T.a ≠ 0 := fun hh => T.det (by change T.b = 0 at hb; rw [hb,hh];ring)
  have he' : T.e = T.a*z := by
    simpa only [hc,hb,zero_mul,zero_add,mul_one,add_zero] using pre_transition he
  have ht := other_square hu
  change T.b = 0 at hb
  change T.c = 0 at hc
  change ((T.c*u+T.e)*t)^2 = (T.a*u+T.b)^2 at ht
  simp only [hb,hc,he',zero_mul,zero_add,add_zero,mul_pow] at ht
  have hh : t^2 = u^2/z^2 := by
    rw [eq_div_iff (pow_ne_zero _ hz)]
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination ht
  unfold full direct
  apply Prod.ext
  case snd => exact congrArg Inv.inv hh
  dsimp only
  apply data_scale (div_ne_zero hn B.det)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := transition_rows G B
  intro i
  fin_cases i <;> simp [entries,div_mul_eq_mul_div,eq_div_iff B.det] <;>
    simp only [T,transition] at hb hc he' h₁ h₂ h₃ h₄ ⊢
  · linear_combination h₁ + B.c*hb
  · linear_combination h₂ + B.e*hb
  · linear_combination h₃ + B.a*hc + B.c*he'
  · linear_combination h₄ + B.b*hc + B.e*he'

theorem reciprocal_scale (hu' : u ≠ 0) (he : pre B z = pre G 1) (hu : duo B u = duo G t)
    (ha : (transition G B).a = 0) (hd : (transition G B).e = 0) :
    full G t = reciprocal B z u := by
  let T := transition G B
  have hn : T.c ≠ 0 := fun hh => T.det (by change T.a = 0 at ha; rw [ha,hh];ring)
  have he' : T.b = T.c*z := by
    symm
    simpa only [ha,hd,zero_mul,zero_add,mul_one,add_zero] using pre_transition he
  have ht := other_square hu
  change T.a = 0 at ha
  change T.e = 0 at hd
  change ((T.c*u+T.e)*t)^2 = (T.a*u+T.b)^2 at ht
  simp only [ha,hd,he',zero_mul,zero_add,add_zero,mul_pow] at ht
  have hh : t^2 = z^2/u^2 := by
    rw [eq_div_iff (pow_ne_zero _ hu')]
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination ht
  unfold full reciprocal
  apply Prod.ext
  case snd => exact congrArg Inv.inv hh
  dsimp only
  apply data_scale (div_ne_zero hn B.det)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := transition_rows G B
  intro i
  fin_cases i <;> simp [entries,div_mul_eq_mul_div,eq_div_iff B.det] <;>
    simp only [T,transition] at ha hd he' h₁ h₂ h₃ h₄ ⊢
  · linear_combination h₁ + B.a*ha + B.c*he'
  · linear_combination h₂ + B.b*ha + B.e*he'
  · linear_combination h₃ + B.c*hd
  · linear_combination h₄ + B.e*hd

end Septic.Parameters
