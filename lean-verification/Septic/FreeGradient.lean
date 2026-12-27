import Septic.PlaneNormals

/-! Записка 47. Ненулевой дифференциал параметра исходной
кривой остаётся ненулевым при фиксированных правых метках. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open IntermediateField Sample

theorem free_gradient [CharZero M] {u : M}
    (hv : IsTranscendenceBasis k (Sum.elim T ![a,b,c])) (hd : Directions d a b c T)
    (hu : AlgebraicIndependent k (Sum.elim T ![u])) : gradientRow d u ≠ 0 := by
  classical
  let y := Sum.elim T ![u]
  obtain ⟨S,hs,hb⟩ := exists_isTranscendenceBasis_superset hu.to_subtype_range
  obtain ⟨δ,hδ⟩ := derive_basis hb (fun z => if (z : M) = u then 1 else 0)
  have he (n) : δ (y n) = if y n = u then 1 else 0 := by
    simpa only [apply_ite (algebraMap k M),map_one,map_zero] using
      hδ ⟨y n,hs (Set.mem_range_self n)⟩
  have hn : δ u = 1 := (he (.inr 0)).trans (if_pos rfl)
  let p := ![a,b,c]
  let D := δ - ∑ i, δ (p i) • d i
  have hg (x) : D x = δ x - ∑ i, δ (p i) * d i x := by
    simp [D,Fin.sum_univ_succ,smul_eq_mul]
  have hz : ∀ x ∈ adjoin k (Set.range (Sum.elim T p)), D x = 0 := by
    apply zero_on_generated
    rintro _ ⟨i,rfl⟩
    rw [hg]
    cases i with
    | inl i =>
      have ht : δ (T i) = 0 := (he (.inl i)).trans (if_neg
        (show y (.inl i) ≠ y (.inr 0) from hu.injective.ne (by simp)))
      simp [ht,hd.stationary]
    | inr i => simp [p,hd.normalized]
  letI := hv.isAlgebraic_field
  have hz' : D u = 0 := zero_on_algebraic (overConstants D _ hz) (Algebra.IsAlgebraic.isAlgebraic u)
  intro h
  have hu' (i) : d i u = 0 := congrFun h i
  simp [hg,hn,hu'] at hz'

end Septic.Diagram
