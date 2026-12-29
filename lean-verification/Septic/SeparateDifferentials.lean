import Septic.InvariantVariation
import Septic.CurveFrame

/-! Записка 49, §7. Две короткие модели с независимыми модулями
не допускают точек над общим полем функции одной переменной
с пропорциональными над полем констант инвариантными формами. -/
namespace Septic.Deformation
open Polynomial IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {p q x y r s : M}

noncomputable def parameter (p : M) := p/(1728-p)
def OnModel (p x y : M) := y^2 = x^3+3*(p/(1728-p))*x+2*(p/(1728-p))

omit [CharZero k] [CharZero M] [IsAlgClosed M] in
theorem parameter_rate (δ : Derivation k M M) (hq : q ≠ 1728) (hd : δ q = 1) :
    δ (parameter q) = 1728 / (1728-q)^2 := by
  have hn : δ 1728 = 0 := by
    simpa only [map_ofNat] using δ.map_algebraMap (1728:k)
  rw [parameter,δ.leibniz_div,map_sub,hn,hd,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp [sub_ne_zero.mpr hq.symm]
  ring

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 900000 in
theorem separate (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hx : Transcendental (pairBase k p q) x) (hr : Transcendental (pairBase k p q) r)
    (hy : y ≠ 0) (hs : s ≠ 0) (ha : OnModel p x y) (hb : OnModel q r s)
    (D : Derivation (pairBase k p q) M M) (hD : D x = y)
    (c : pairBase k p q) (hc : c ≠ 0) : D r ≠ (c:M)*s := by
  intro h
  let F := pairBase k p q
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure _ M).isAlgClosed
  have hp : p ∈ F := (algebraicClosure k⟮p,q⟯ M).algebraMap_mem (⟨p,subset_adjoin k _ (by simp)⟩ : k⟮p,q⟯)
  have hq : q ∈ F := (algebraicClosure k⟮p,q⟯ M).algebraMap_mem (⟨q,subset_adjoin k _ (by simp)⟩ : k⟮p,q⟯)
  obtain ⟨_,ht,hf⟩ := pair_fiber hi hm
  obtain ⟨δ,_,hd,_,_,hδ⟩ := frame hi hp hq hm hx D hD hy ha
  have hn : D ≠ 0 := fun h0 => hy (hD.symm.trans (by rw [h0,Derivation.zero_apply]))
  have he : δ (c:M) ∈ F := scalar_of_killed ht hf D hn (by
    rw [hδ,show D (c:M) = 0 from D.map_algebraMap c,map_zero])
  have hq' : Transcendental k q := hi.transcendental 1
  have h0 : q ≠ 0 := fun hz => hq' (hz.symm ▸ (isAlgebraic_zero : IsAlgebraic k (0:M)))
  have h1 : q ≠ 1728 := fun hz => hq' (hz.symm ▸ (isAlgebraic_nat 1728 : IsAlgebraic k (1728:M)))
  let t : F := ⟨q,hq⟩
  have ht0 : t ≠ 0 := fun hz => h0 (congrArg Subtype.val hz)
  have ht1 : t ≠ 1728 := fun hz => h1 (congrArg Subtype.val hz)
  have hw := sub_ne_zero.mpr ht1.symm
  have hu : parameter t + 1 ≠ 0 := by
    rw [parameter,div_add_one hw]
    simp [hw]
  have hg : s^2 = aeval r (cubic (parameter t)) := by
    simp only [cubic,parameter,map_add,map_mul,map_div₀,map_pow,aeval_C,aeval_X,map_ofNat]
    exact hb
  have hj : δ (algebraMap F M (parameter t)) = algebraMap F M (1728/(1728-t)^2) := by
    simp only [parameter,map_div₀,map_sub,map_pow,map_ofNat]
    exact parameter_rate δ h1 hd
  exact div_ne_zero (show (1728:F) ≠ 0 by norm_num) (pow_ne_zero 2 hw)
    (invariant_variation ht hr D δ hc hs (div_ne_zero ht0 hw) hu hg h (hδ r) hj
      (show δ (algebraMap F M c) = algebraMap F M (⟨_,he⟩ : F) from rfl))

end Septic.Deformation
