import Septic.SimplePoles

/-! Записка 43, лемма 3. Многочлен с простым корнем не является
квадратом в рациональном поле. Знаменатели учтены с кратностью. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : M}

theorem simple_odd (hp : Transcendental F p) {P : F[X]} {a : F}
    (h : rootMultiplicity a P = 1) {r : M} (hr : r ∈ F⟮p⟯) :
    aeval p P ≠ r*r := by
  intro he
  have hn : P ≠ 0 := by intro hz; simp [hz] at h
  have hi := transcendental_iff_injective.mp hp
  have hz : aeval p P ≠ 0 := fun h' => hn (hi (h'.trans (map_zero _).symm))
  obtain ⟨u,v,hu⟩ := (mem_adjoin_simple_iff F _).mp hr
  rw [hu] at he
  have hv : aeval p v ≠ 0 := by intro h'; rw [h',div_zero,mul_zero] at he; exact hz he
  have hv' : v ≠ 0 := by intro h'; exact hv (by rw [h',map_zero])
  have heq : P*(v*v) = u*u := by
    apply hi
    rw [map_mul,map_mul,map_mul,he]
    field_simp
  have hl := mul_ne_zero hn (mul_ne_zero hv' hv')
  have hh := congrArg (rootMultiplicity a) heq
  rw [rootMultiplicity_mul hl,h,rootMultiplicity_mul (mul_ne_zero hv' hv'),
    rootMultiplicity_mul (heq ▸ hl : u*u ≠ 0)] at hh
  omega

theorem simple_linear {a : F} {P : F[X]} (h : eval a P ≠ 0) :
    rootMultiplicity a ((C a - X)*P) = 1 := by
  have he : (C a-X)*P = (X-C a)*(-P) := by ring
  have hn : eval a (-P) ≠ 0 := by rw [eval_neg]; exact neg_ne_zero.mpr h
  have hp : -P ≠ 0 := fun hz => hn (by rw [hz,eval_zero])
  rw [he,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) hp),
    rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero (show ¬ IsRoot (-P) a from hn),add_zero]

end Septic
