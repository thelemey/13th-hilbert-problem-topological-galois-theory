import Septic.QuarticMotionQuotient

/-! Записка 62. §5. Первый член выхода не является постоянным вектором. -/
namespace Septic.QuarticMotion
open Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y d : Label → M} {i j : Label}
open Polynomial
variable {U W Z : M} {f : M → M} {p : Fin 3 → M}

noncomputable def response (q d : Label → M) (U W Z : M) (p : Fin 3 → M) (i : Label) :=
  velocity U W Z (q i) (d i) (p 0) (p 1) (p 2)

theorem response_value (q d : Label → M) (U W Z : M) (p : Fin 3 → M) (i : Label) :
    response q d U W Z p i = eval (q i) (derivative (quartic U W Z)) * d i + cubic p (q i) := by
  unfold response velocity cubic
  ring

theorem leading_nonconstant [CharZero M] {s : M} (he : quartic U W Z = factor q - C s)
    (hc : (univ.image q).card = 4) (hd : BlockSums q d) (hn : d ≠ 0 ∨ p ≠ 0) :
    ∃ i, response q d U W Z p i ≠ response q d U W Z p 0 := by
  by_contra! h
  let d' : Tangent q := ⟨d,tangent_iff.mpr hd⟩
  have hh (i : Label) : variations q (quartic U W Z) (d',p,0) i = response q d U W Z p 0 := by
    rw [variations_value,add_zero,← h i,response_value]
  obtain ⟨hz,hp,_⟩ := variation_eq_constant he hc hh
  exact hn.elim (fun h => h (congrArg Subtype.val hz)) (fun h => h hp)

theorem projections [CharZero M] (hd : BlockSums q d) (U W Z : M) (p : Fin 3 → M) :
    innerPart q (response q d U W Z p) =
      (fun i => d i * eval (q i) (derivative (quartic U W Z))) ∧
    means q (response q d U W Z p) = (fun t => cubic p t.val) := by
  apply split_unique (hd.multiply (fun y => eval y (derivative (quartic U W Z))))
  funext i
  rw [response_value,mul_comm]
  rfl

end Septic.QuarticMotion
