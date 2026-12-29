import Septic.ControlBranch

/-! Записка 49, предложение 3. Одна тройка ветвей в общем
поле четырнадцати независимых переменных. -/
namespace Septic.Control
open IntermediateField Diagram
variable {k F N : Type} [Field k] [Field F] [Field N] [Algebra k F] [Algebra k N]
    [Algebra F N] [IsScalarTower k F N] [CharZero k] [IsAlgClosed N]
    {a b c u : F} {x : Label → F} {T v : Label → N}

theorem branch_speeds (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k F = 3) (hu : Transcendental k u)
    (hg : AlgebraicIndependent F (Sum.elim T v)) (δ : Fin 3 → Derivation k N N)
    (hp : ∀ i j, δ i (algebraMap F N (![a,b,c] j)) = if j = i then 1 else 0)
    (D : Fin 3 → Derivation k F F) (hD : ∀ i j, D i (![a,b,c] j) = if j = i then 1 else 0)
    (hy : ∀ i l, δ i (T l) = v l * algebraMap F N (D i (x l))) :
    ∃ U W z, RegularPencil (algebraMap F N ∘ x) T U W z ∧ NonzeroJacobians δ U W z ∧
      OnPlane δ (algebraMap F N u) U W z ∧ Branches δ T U W z := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  letI : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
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
  have hy' (i l) : δ i (φ (t l)) = v l * φ (j (D i (x l))) := by
    rw [show φ (t l) = T l from congrFun hT l]
    exact hy i l
  have hb' : IsTranscendenceBasis k ![a,b,c] :=
    hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [he])
  have hd' (i l) : d i (j (![a,b,c] l)) = if l = i then 1 else 0 := by
    fin_cases l
    · exact hd.normalized i 0
    · exact hd.normalized i 1
    · exact hd.normalized i 2
  have heq (i y) : d i (j y) = j (D i y) := by
    apply sub_eq_zero.mp
    apply (Submodule.mem_bot F).mp
    exact derivative_difference hb' (D i) (d i) ⊥ (fun l => by
      change d i (j (![a,b,c] l)) - j (D i (![a,b,c] l)) ∈ _
      rw [hd',hD,apply_ite j,map_one,map_zero,sub_self]
      exact Submodule.zero_mem _) y
  have hh := independent_derivatives hb hd hp' (fun l i => j (D i (x l))) hy'
  refine ⟨mapForm φ U,mapForm φ W,φ ∘ z,?_,hh.minors hv hj,hh.plane hv hq,?_⟩
  · rw [← hT]
    exact h.map φ
  · rw [← hT]
    intro n
    rw [Function.comp_apply,← map_member]
    apply branch hd ht.1.injective (hx.map j) hh hv _ (hq.s n)
    intro i l
    rw [Function.comp_apply,heq]
    exact hy' i l

end Septic.Control
