import Septic.WildCenter
import Septic.HasseRatioShift

/-! Записка 56. §4. Перенос начала координат для двух ненулевых постоянных вычетов. -/
namespace Septic.Wild
open HasseWitt HasseWitt.Ratio3 IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [CharZero Ω] [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K}
    [CharP (Resid W) 17] {f : R →+* K} {g : R →+* Resid W}
    {a b c : Ω} {U Z : Ratio3 R} {l : K} {x : Label → Ω}
    (hf : ∀ i, Reduces W (f i) (g i)) (hl : Reduces W l 14) (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x)

include hf hl hi hx in
theorem start_shift {r s : R} (hu : U.Constant g (g r)) (hz : Z.Constant g (g s))
    (huz : U.Nondegenerate Z g (g r) (g s))
    : let e := (algebraMap K Ω).comp f
      ∃ (V : ValuationSubring Ω) (j : Resid W →+* Resid V), ExtendsPlace W V j ∧
        ∀ D : IntermediateField K Ω, D ≤ pairClosure K (U.value e a b c) (Z.value e a b c) →
          Starts D V a b c x l := by
  obtain ⟨V,j,hj,h⟩ := start_zero hf hl hi hx (center_vanishes hu.1 hu.2)
    (center_vanishes hz.1 hz.2) huz.centered
  refine ⟨V,j,hj,fun D hD => h D ?_⟩
  rw [center_value (generic_nonzero hf hi hu.2),center_value (generic_nonzero hf hi hz.2)]
  intro y hy
  apply pair_algebraic.mpr
  rw [RingHom.comp_apply,RingHom.comp_apply,translate_pair]
  exact pair_algebraic.mp (hD hy)

end Septic.Wild
