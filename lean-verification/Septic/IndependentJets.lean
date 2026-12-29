import Septic.PencilSpeeds

/-! Записка 49, предложение 3. Семь независимых множителей
перед разными дифференциалами dxᵢ. -/
namespace Septic.Diagram
variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    [Algebra M N] [IsScalarTower k M N] {d : Fin 3 → Derivation k M M}
    {δ : Fin 3 → Derivation k N N} {v : Label → N} {a b c u : M}
    {x T : Label → M} {U W : Form M} {z : Row M}
open Sample

theorem independent_derivatives [CharZero M]
    (hv : IsTranscendenceBasis k (Sum.elim T ![a,b,c])) (hd : Directions d a b c T)
    (hp : ∀ i j, δ i (algebraMap M N (![a,b,c] j)) = if j = i then 1 else 0)
    (m : Label → Row M) (ht : ∀ i l, δ i (algebraMap M N (T l)) = v l * algebraMap M N (m l i)) :
    GradientLift d δ v := by
  intro y i
  have he (j) : δ i (algebraMap M N (Sum.elim T ![a,b,c] j)) -
      algebraMap M N (d i (Sum.elim T ![a,b,c] j)) ∈ AtRest.vanishing M v := by
    cases j with
    | inl l =>
      rw [Sum.elim_inl,hd.stationary,map_zero,sub_zero,ht]
      change AtRest v _ (0 : M)
      simpa only [zero_mul] using (AtRest.speed v l).mul (AtRest.scalar v (m l i))
    | inr j =>
      simp only [Sum.elim_inr,hp,hd.normalized,apply_ite (algebraMap M N),map_one,map_zero,sub_self]
      exact Submodule.zero_mem _
  have hx : AtRest v (δ i (algebraMap M N y) - algebraMap M N (d i y)) (0 : M) :=
    derivative_difference hv (d i) (δ i) (AtRest.vanishing M v) he y
  simpa only [sub_add_cancel,zero_add] using hx.add (AtRest.scalar v (d i y))

end Septic.Diagram

namespace Septic
open IntermediateField Diagram
variable {k F N : Type} [Field k] [Field F] [Field N] [Algebra k F] [Algebra k N]
    [Algebra F N] [IsScalarTower k F N] [CharZero k] [IsAlgClosed N]
    {a b c u : F} {x : Label → F} {T v : Label → N}

theorem independent_pencil_speeds (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k F = 3) (hu : Transcendental k u)
    (hg : AlgebraicIndependent F (Sum.elim T v)) (δ : Fin 3 → Derivation k N N)
    (hp : ∀ i j, δ i (algebraMap F N (![a,b,c] j)) = if j = i then 1 else 0)
    (m : Label → Row F) (hy : ∀ i l, δ i (T l) = v l * algebraMap F N (m l i)) :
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
  have hy' (i l) : δ i (φ (t l)) = v l * φ (j (m l i)) := by
    rw [show φ (t l) = T l from congrFun hT l]
    exact hy i l
  have hh := independent_derivatives hb hd hp' (fun l => j ∘ m l) hy'
  refine ⟨mapForm φ U,mapForm φ W,φ ∘ z,?_,hh.minors hv hj,hh.plane hv hq⟩
  rw [← hT]
  exact h.map φ

end Septic
