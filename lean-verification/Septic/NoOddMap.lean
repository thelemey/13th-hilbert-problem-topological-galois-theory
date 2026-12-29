import Septic.OddPullback
import Septic.SeparateDifferentials

/-! Записка 49, §7. Отсутствие рациональной карты вида
(r(x),y t(x)) между короткими моделями независимых модулей. -/
namespace Septic.Deformation
open Polynomial IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {p q x y r s : M}

section
variable {F : IntermediateField k M}
set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 650000 in
omit [CharZero M] [IsAlgClosed M] in
theorem model_identity (hp : p ∈ F) (ht : Transcendental k p) (ha : OnModel p x y)
    (hx : Transcendental F x) :
    y ≠ 0 ∧ ∃ u : F, u ≠ 0 ∧ u+1 ≠ 0 ∧ y^2 = aeval x (cubic u) := by
  let t : F := ⟨p,hp⟩
  have hn : t ≠ 0 := by
    intro he
    have hh : p = 0 := congrArg Subtype.val he
    exact ht (hh.symm ▸ (isAlgebraic_zero : IsAlgebraic k (0:M)))
  have ht' : t ≠ 1728 := by
    intro he
    have hh : p = 1728 := congrArg Subtype.val he
    exact ht (hh.symm ▸ (isAlgebraic_nat 1728 : IsAlgebraic k (1728:M)))
  have hw := sub_ne_zero.mpr ht'.symm
  have hu : parameter t + 1 ≠ 0 := by
    rw [parameter,div_add_one hw]
    simp [hw]
  have hg : y^2 = aeval x (cubic (parameter t)) := by
    simp only [cubic,parameter,map_add,map_mul,map_div₀,map_pow,aeval_C,aeval_X,map_ofNat]
    exact ha
  refine ⟨?_,_,div_ne_zero hn hw,hu,hg⟩
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at hg
  exact (map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr (cubic_ne _) hg.symm

omit [CharZero k] [IsAlgClosed M] in
theorem along_curve (ht : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hx : Transcendental F x) (hr : Transcendental F r) (hy : y ≠ 0) :
    ∃ D : Derivation F M M, D x = y ∧ D r ≠ 0 := by
  obtain ⟨d,hd⟩ := coordinates_of_independent (algebraicIndependent_iff_transcendental.mpr hx)
  let D := y • d 0
  have hD : D x = y := by
    change y * d 0 x = y
    rw [show d 0 x = 1 from (hd 0 0).trans (if_pos rfl),mul_one]
  have hn : D ≠ 0 := fun h0 => hy (hD.symm.trans (by rw [h0,Derivation.zero_apply]))
  exact ⟨D,hD,fun hz => hr (algebraic_mem_of (scalar_of_killed ht hf D hn hz))⟩
end

set_option maxHeartbeats 650000 in
theorem no_odd_map (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hx : Transcendental (pairBase k p q) x) (hr : Transcendental (pairBase k p q) r)
    (ha : OnModel p x y) (hb : OnModel q r s)
    (hrx : r ∈ (pairBase k p q)⟮x⟯) (hsx : s/y ∈ (pairBase k p q)⟮x⟯) : False := by
  let F := pairBase k p q
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure _ M).isAlgClosed
  have hp : p ∈ F := (algebraicClosure k⟮p,q⟯ M).algebraMap_mem (⟨p,subset_adjoin k _ (by simp)⟩ : k⟮p,q⟯)
  have hq : q ∈ F := (algebraicClosure k⟮p,q⟯ M).algebraMap_mem (⟨q,subset_adjoin k _ (by simp)⟩ : k⟮p,q⟯)
  obtain ⟨_,ht,hf⟩ := pair_fiber hi hm
  obtain ⟨hy,u,hu,hu',he⟩ := model_identity hp (hi.transcendental 0) ha hx
  obtain ⟨hs,v,hv,hv',hg⟩ := model_identity hq (hi.transcendental 1) hb hr
  obtain ⟨D,hd,hn⟩ := along_curve ht hf hx hr hy
  obtain ⟨c,hc,h⟩ := odd_pullback hx hy hs hu hu' hv hv' he hg hrx hsx D hd hn
  exact separate hi hm hx hr hy hs ha hb D hd c hc h

end Septic.Deformation
