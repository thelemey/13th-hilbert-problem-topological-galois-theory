import Septic.UltraPencil

/-! Записка 47. Одновременный спуск всех открытых условий
и уравнений регулярного пучка в компоненты ультрастепени. -/
namespace Septic.Diagram
open Filter
open scoped Ultra
variable {ι M : Type} [Field M] {L : Ultrafilter ι} {U W : ι → Form M}
    {x T : ι → Label → M} {z : ι → Row M}

theorem large_values (h : RegularPencil (ultraTuple L x) (ultraTuple L T)
    (ultraForm L U) (ultraForm L W) (ultraTuple L z)) :
    ∀ᶠ s in (L : Filter ι), ∀ i l n, l ≠ n →
      separatesPair (member (U s) (W s) (z s i)) (T s l) (T s n) ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun l => eventually_all.mpr fun n => ?_
  by_cases hn : l = n
  · exact Eventually.of_forall fun _ h => (h hn).elim
  exact ((germ_nonzero (U := L) (f := fun s =>
    separatesPair (member (U s) (W s) (z s i)) (T s l) (T s n))).mp
      (h.values i l n hn)).mono fun _ hs _ => hs

theorem large_denominators (h : RegularPencil (ultraTuple L x) (ultraTuple L T)
    (ultraForm L U) (ultraForm L W) (ultraTuple L z)) :
    ∀ᶠ s in (L : Filter ι), ∀ i, jDen (familyQ (U s) (W s) (z s) i) ≠ 0 ∧
      muDen (familyQ (U s) (W s) (z s) i) (residualX (U s) (W s)) ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  exact ((germ_nonzero (U := L) (f := fun s => jDen (familyQ (U s) (W s) (z s) i))).mp
    (h.denominators i).1).and ((germ_nonzero (U := L) (f := fun s =>
    muDen (familyQ (U s) (W s) (z s) i) (residualX (U s) (W s)))).mp (h.denominators i).2)

theorem large_regular (h : RegularPencil (ultraTuple L x) (ultraTuple L T)
    (ultraForm L U) (ultraForm L W) (ultraTuple L z)) :
    ∀ᶠ s in (L : Filter ι), RegularPencil (x s) (T s) (U s) (W s) (z s) := by
  have hw := (germ_nonzero (U := L) (f := fun s => determinant (W s))).mp h.lead
  have hz : ∀ᶠ s in (L : Filter ι), ∀ i, determinant (member (U s) (W s) (z s i)) = 0 :=
    eventually_all.mpr fun i => (large_eq (U := L) (fun s =>
      determinant (member (U s) (W s) (z s i))) 0).mp ((h.branches _).mpr ⟨i,rfl⟩)
  have hc : ∀ᶠ s in (L : Filter ι), ∀ i, GoodChart (member (U s) (W s) (z s i)) ∧
      GoodChart (transpose (member (U s) (W s) (z s i))) := by
    refine eventually_all.mpr fun i => ?_
    let A (s) := member (U s) (W s) (z s i)
    exact (large_chart (L := L) (U := A) (h.charts i).1).and
      (large_chart (L := L) (U := transpose ∘ A) (h.charts i).2)
  have hr := (germ_nonzero (U := L) (f := fun s => baseResultant (U s) (W s))).mp h.resultant
  have hm := (germ_nonzero (U := L) (f := fun s => residualNormal (U s) (W s) 0)).mp h.minor
  have he : ∀ᶠ s in (L : Filter ι), ∀ i, residualX (U s) (W s) ≠ x s i :=
    eventually_all.mpr fun i => (large_ne (U := L) (fun s => residualX (U s) (W s))
      (fun s => x s i)).mp (h.eighth i)
  have hj := large_injective (L := L) (f := fun s => familyJ (U s) (W s) (z s)) h.j_injective
  filter_upwards [large_block (x := x) (T := T) (X' := ultraTuple L x) (Y' := ultraTuple L T)
    (L := L) (germMap L M) (fun _ => germ_nonzero.mp) (fun _ => rfl) (fun _ => rfl) h.rank,large_fits (a := 1) (b := 0) h.left,
    large_fits (a := 0) (b := 1) h.right,hw,large_injective h.distinct,hz,hc,
    large_values h,hr,hm,he,large_denominators h,hj] with s h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  exact ⟨h₀,h₁,h₂,h₃,h₄,three_only h₃ h₄ h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩

end Septic.Diagram
