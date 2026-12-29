import Septic.HasseRatioRow
import Septic.HasseRatioBase
import Septic.HasseJacobianConclusion

/-! Записка 55. §6. Спуск с поперечной пары к обоим утверждениям (1) при выбранном масштабе. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {W : ValuationSubring K} {V : ValuationSubring Ω} {j : Resid W →+* Resid V}
    {f : R →+* K} {g : R →+* Resid W} {a b c : Ω} {d : K} {t p q : Resid V}
    (hf : ∀ i, Reduces W (f i) (g i)) (hj : ExtendsPlace W V j)
    (ha : Reduces V a t) (hb : Reduces V b t) (hc : Reduces V c (t^6))
    (hp : Reduces V ((b-a)/algebraMap K Ω d) p)
    (hq : Reduces V ((c-a^6)/algebraMap K Ω d) q)
    {U Z : Ratio3 R} (hu : U.Vanishes g) (hz : Z.Vanishes g)
    (huz : U.Transverse Z g)
    (su : ScaledCoeffs W d (onCurve f U.num)) (sz : ScaledCoeffs W d (onCurve f Z.num))
    (hi : letI := j.toAlgebra; AlgebraicIndependent (Resid W) ![t,p,q])
    [CharZero Ω] [IsAlgClosed Ω] [CharP (Resid W) 17] {l : K} {x : Label → Ω}
    {D : IntermediateField K Ω}

namespace Ratio3

include hf hj ha hb hc hp hq hu hz huz su sz hi

set_option maxHeartbeats 800000 in
theorem conclusion_at_scale (hd : d ≠ 0) (hl : Reduces W l 14) (hx : RootLabels a b c x)
    (hD : let e := (algebraMap K Ω).comp f
          D ≤ pairClosure K (U.value e a b c) (Z.value e a b c)) :
    Conclusion a b c x (orientedBase K a b c x ⊔ D) (algebraMap K Ω l) := by
  let e := (algebraMap K Ω).comp f
  let u := U.value e a b c
  let z := Z.value e a b c
  let F := pairClosure K u z
  letI : IsAlgClosed F := pair_closed
  letI := j.toAlgebra
  letI := charP_of_injective_algebraMap' (Resid W) (Resid V) 17
  have ht : Transcendental (Resid W) t := hi.transcendental 0
  have he (r : R) : Reduces V (algebraMap K Ω (f r)) (j.comp g r) := hj.map (hf r)
  have h₁ := U.row_of_mem hb hc he ha (hu.at_parameter ht)
    (show u ∈ F from pair_subset (mem_adjoin_pair_left K u z))
  have h₂ := Z.row_of_mem hb hc he ha (hz.at_parameter ht)
    (show z ∈ F from pair_subset (mem_adjoin_pair_right K u z))
  have hF (y : F) : IsAlgebraic K⟮u,z⟯ (algebraMap F Ω y) := pair_algebraic.mp y.property
  obtain ⟨hcl,htr,hb',hl'⟩ := transverse_base hf hj ha hb hc hp hq hu hz huz su sz hi hd hF
  letI := hcl
  have hr := hj.map hl
  rw [map_ofNat] at hr
  letI : IsScalarTower K F⟮a⟯ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : D ≤ F := hD
  have hh : D ≤ F⟮a⟯⟮b,c⟯.restrictScalars K := by
    intro w hw
    exact F⟮a⟯⟮b,c⟯.algebraMap_mem (algebraMap F F⟮a⟯ (⟨w,hm hw⟩ : F))
  exact jacobian_conclusion (a:=parameter F a) htr ha hb hc hr hb' hl' h₁ h₂
    (huz.at_parameter ht) hx hh

end Ratio3

end Septic.HasseWitt
