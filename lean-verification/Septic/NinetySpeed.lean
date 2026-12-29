import Septic.SpeedDiagram

/-! Записка 52. Выбор из записки 48 с сохранением исходной орбиты и многочлена степени не выше 13. -/
namespace Septic.Ninety
open Filter IntermediateField
open scoped Ultra
variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra E M]
    {D : IntermediateField k M} {π : A7 ≃* (M ≃ₐ[E] M)} {w : Label → M} {u : M}
    {d : Derivation k M M}
variable {N : Type} [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    [Algebra k E] [IsScalarTower k E M] {a b c : M} {x : Label → M}
open Diagram

theorem prescribed_speeds (N : Type) [Field N] [Algebra M N] [Algebra k N]
    [IsScalarTower k M N] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    (hw : PermutesSeven π w) (hin : Function.Injective w) (hm : ∀ i, w i ∈ D) (hi : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (he : Algebra.trdeg k M = 3) (hd : Algebra.trdeg k D = 1) :
    ∃ (P : Polynomial k) (t : Label → M), P.natDegree ≤ 13 ∧ t = polynomialLabels P w ∧ GoodChoice N π D x t ∧
      ∃ δ : Derivation k N N, ∀ p q : N,
        AlgebraicIndependent (D.map (IsScalarTower.toAlgHom k M N)) ![q,p] →
        speedDet (algebraMap M N ∘ t) (δ ∘ (algebraMap M N ∘ t)) p q ≠ 0 := by
  obtain ⟨u,hu,hn,_,d,hδ⟩ := invariant_coordinate π hw hin D hm
  obtain ⟨q,hq,hh⟩ := CurveChoice.open_pencil N hi hx he hd hu hn π w d
  obtain ⟨P,t,hP,ht,hp,hj,ha,hr,hs,hc⟩ :=
    curve_jets π hw hin hd hm hu hn hδ (mul_ne_zero hq (speedTest_ne M))
  rw [map_mul] at hs
  have hv := right_ne_zero_of_mul hs
  rw [curveJet,speedTest_eval] at hv
  let s : CurveChoice π D w u d := ⟨t,⟨P,hP,ht⟩,hp,hj,ha,hr,hc⟩
  let j := IsScalarTower.toAlgHom k M N
  let δ := prolong N d
  letI : CharZero N := charZero_of_injective_algebraMap (algebraMap M N).injective
  refine ⟨P,t,hP,ht,⟨hp,hj,ha,hr,hh s (left_ne_zero_of_mul hs)⟩,δ,fun p r hpr => ?_⟩
  have hD : Algebra.trdeg k (D.map j) = 1 := (D.equivMap j).trdeg_eq.symm.trans hd
  have hn' : Transcendental k (j u) := fun h => hn ((isAlgebraic_algHom_iff j j.injective).mp h)
  have he' : δ (j u) = 1 := (prolong_spec d u).trans (by rw [hδ,map_one])
  have hm' (i) : (algebraMap M N ∘ t) i ∈ D.map j := ⟨_,ha i,rfl⟩
  apply curve_speed_generic hD (show j u ∈ D.map j from ⟨_,hu,rfl⟩) hn' he' hm' _ hpr
  have ht' : δ ∘ (algebraMap M N ∘ t) = algebraMap M N ∘ (d ∘ t) :=
    funext fun i => prolong_spec d (t i)
  change speedDet t (d ∘ t) 0 1 ≠ 0 at hv
  have hne := (map_ne_zero_iff _ (algebraMap M N).injective).mpr hv
  rw [speedDet_map,map_zero,map_one] at hne
  rwa [ht']

end Septic.Ninety
