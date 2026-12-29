import Septic.SlopeValue

/-! Записка 49, §7. Совместимость подстановки со сложением точек вне конечного множества. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
open Filter
variable {W : WeierstrassCurve F} {r z m : M} {c d s : F}

def At (w : Place F M) : Points W M → W.toAffine.Point → Prop
  | .zero, .zero => True
  | .some (x := x) (y := y) _, .some (x := a) (y := b) _ => Value w x a ∧ Value w y b
  | _, _ => False

namespace At
variable {P Q : Points W M} {A B : W.toAffine.Point}

theorem unique (hp : At w P A) (hq : At w P B) : A = B := by
  cases P <;> cases A <;> cases B <;> simp only [At] at hp hq <;> try contradiction
  · rfl
  obtain ⟨hx,hy⟩ := hp
  obtain ⟨ha,hb⟩ := hq
  obtain rfl := hx.unique ha
  obtain rfl := hy.unique hb
  rfl

theorem neg (hp : At w P A) : At w (-P) (-A) := by
  cases P <;> cases A <;> simp only [At] at hp <;> try contradiction
  · trivial
  exact ⟨hp.1,Value.negY W hp.1 hp.2⟩

theorem general_add [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (P Q : Points W M) :
    ∀ᶠ w : Place F M in cofinite, ∀ A B, At w P A → At w Q B → At w (P+Q) (A+B) := by
  cases P with
  | zero =>
    refine Eventually.of_forall fun w A B hp hq => ?_
    cases A with
    | zero => simpa only [show (Point.zero : Points W M) = 0 from rfl,
        show (Point.zero : W.toAffine.Point) = 0 from rfl,zero_add] using hq
    | some _ => exact False.elim hp
  | @some x y hp =>
    cases Q with
    | zero =>
      refine Eventually.of_forall fun w A B ha hb => ?_
      cases B with
      | zero => simpa only [show (Point.zero : Points W M) = 0 from rfl,
          show (Point.zero : W.toAffine.Point) = 0 from rfl,add_zero] using ha
      | some _ => exact False.elim hb
    | @some r z hq =>
      filter_upwards [Value.compare h x r,Value.compare h y ((W.baseChange M).toAffine.negY r z)] with w hx hy A B ha hb
      cases A with
      | zero => exact False.elim ha
      | @some a b hA =>
        cases B with
        | zero => exact False.elim hb
        | @some c d hB =>
          obtain ⟨hu,hv⟩ := show Value w x a ∧ Value w y b from ha
          obtain ⟨hr,hz⟩ := show Value w r c ∧ Value w z d from hb
          have he := hx a c hu hr
          have hg := hy b _ hv (Value.negY W hr hz)
          by_cases ht : a = c ∧ b = W.toAffine.negY c d
          · rw [Point.add_of_Y_eq (he.mp ht.1) (hg.mp ht.2),Point.add_of_Y_eq ht.1 ht.2]
            trivial
          have ht' : ¬ (x = r ∧ y = (W.baseChange M).toAffine.negY r z) :=
            fun hu => ht ⟨he.mpr hu.1,hg.mpr hu.2⟩
          have hs := Value.slope W hu hr hv hz he (by
            intro eq
            have he' := fun h => ht ⟨eq,h⟩
            have hd := Y_eq_of_Y_ne hA.1 hB.1 eq he'
            intro hh
            exact he' (hh.trans (by rw [eq,hd]))) (fun hx hy => ht ⟨hx,hy⟩) (fun hx hy => ht' ⟨hx,hy⟩)
          rw [Point.add_some ht',Point.add_some ht]
          exact ⟨Value.addX W hu hr hs,Value.addY W hu hr hv hs⟩

end At

end Septic.Pic
