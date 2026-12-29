import Septic.PointedMultiplicity

/-! Записка 49, §6. Сумма семи точек отмеченной квартики.
Из сечения P(x)+vL(x), проходящего через начало и эти точки,
получаем равенство в группе точек Вейерштрасса. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine Cubic Polynomial
open scoped Classical
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q : M}
    [(pointed Q).IsElliptic] {x v : Label → M}

theorem sheet_injective (hq : q^2 = Q 0) (hn : q ≠ 0) (hi : Function.Injective x)
    (hx : ∀ i, x i ≠ 0) (hv : ∀ i, v i^2 = quarticAt Q (x i)) :
    Function.Injective (fun i => sheet hq hn (hx i) (hv i)) := by
  intro i j he
  simp only [sheet,Point.some.injEq] at he
  have hh : (x i,v i) = (x j,v j) :=
    image_injective hq hn ⟨hx i,hv i⟩ ⟨hx j,hv j⟩ (Prod.ext he.1 he.2)
  exact hi (congrArg Prod.fst hh)

theorem section_vanishes (hq : q^2 = Q 0) (hn : q ≠ 0) {r s : M}
    (hr : r ≠ 0) (hs : s^2 = quarticAt Q r)
    {P L : M[X]} (hp : P.natDegree ≤ 4) (hl : L.natDegree ≤ 2)
    (he : P.eval r + s*L.eval r = 0) :
    sectionFunction Q q P L ∈ atPoint (sheet hq hn hr hs) := by
  have g := graph_image Q hn hr s
  have h := (equation_iff_nonsingular (W := pointed Q)).mp (g.forward hq hn hr hs)
  rw [sheet,← value_zero,sectionFunction,g.cleared_value h (g.den_value hq hn hr hs h) hp hl,
    he,mul_zero,zero_mul]

theorem sum_from_section (hq : q^2 = Q 0) (hn : q ≠ 0) (hi : Function.Injective x)
    (hx : ∀ i, x i ≠ 0) (hv : ∀ i, v i^2 = quarticAt Q (x i))
    (hm : (4:ℕ) • mate hq hn ≠ 0)
    (hs : ∀ i, sheet hq hn (hx i) (hv i) ≠ -mate hq hn)
    {P L : M[X]} (hp : P.natDegree ≤ 4) (hl : L.natDegree ≤ 2)
    (ho : P.eval 0 + q*L.eval 0 = 0) (hL : L.eval 0 ≠ 0)
    (he : ∀ i, P.eval (x i) + v i*L.eval (x i) = 0) :
    ∑ i, sheet hq hn (hx i) (hv i) = (4:ℕ) • mate hq hn := by
  exact seven_distinct _ _ (sheet_injective hq hn hi hx hv)
    (fun _ => Point.some_ne_zero _) (Point.some_ne_zero _) hs
    (section_ne hq hn hm hp hl ho hL)
    (fun i => section_vanishes hq hn (hx i) (hv i) hp hl (he i))
    (section_fourfold hq hn P L) (section_weight hq ho)

end Septic.Diagram.Pointed
