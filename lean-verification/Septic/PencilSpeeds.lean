import Septic.FreeOver
import Septic.IndependentSpeeds

/-! Записка 47. Существование трёх ветвей при независимых
значениях и скоростях правых меток в любом надполе. -/
namespace Septic
open IntermediateField Diagram
variable {k F N : Type} [Field k] [Field F] [Field N] [Algebra k F] [Algebra k N]
    [Algebra F N] [IsScalarTower k F N] [CharZero k] [IsAlgClosed N]
    {a b c u : F} {x : Label → F} {T v : Label → N}

theorem pencil_speeds (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k F = 3) (hu : Transcendental k u)
    (hg : AlgebraicIndependent F (Sum.elim T v)) (δ : Fin 3 → Derivation k N N)
    (hp : ∀ i j, δ i (algebraMap F N (![a,b,c] j)) = if j = i then 1 else 0)
    (m : Row F) (hy : ∀ i l, δ i (T l) = v l * algebraMap F N (m i)) :
    ∃ U W z, RegularPencil (algebraMap F N ∘ x) T U W z ∧ NonzeroJacobians δ U W z ∧
      OnPlane δ (algebraMap F N u) U W z := by
  let E := adjoin F (Set.range T)
  let M := algebraicClosure E N
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  letI : IsScalarTower k F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k M N := IsScalarTower.of_algebraMap_eq fun y =>
    IsScalarTower.algebraMap_apply k F N y
  letI : IsAlgClosed M := (algebraicClosure.isAlgClosure E N).isAlgClosed
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨hv,t,ht,hT⟩ := independent_speeds hg
  obtain ⟨hb,d,U,W,z,hd,h,hj,hq⟩ := free_over hi hx he ht hu
  let φ := algebraMap M N
  let j := algebraMap F M
  have hp' (i l) : δ i (φ (![j a,j b,j c] l)) = if l = i then 1 else 0 := by
    fin_cases l
    · exact hp i 0
    · exact hp i 1
    · exact hp i 2
  have hy' (i l) : δ i (φ (t l)) = v l * φ (j (m i)) := by
    rw [show φ (t l) = T l from congrFun hT l]
    exact hy i l
  have hh := moving_derivatives hb hd hp' (j ∘ m) hy'
  refine ⟨mapForm φ U,mapForm φ W,φ ∘ z,?_,hh.minors hv hj,hh.plane hv hq⟩
  rw [← hT]
  exact h.map φ

end Septic
