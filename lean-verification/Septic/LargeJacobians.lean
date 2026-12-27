import Septic.LargePlane

/-! Записка 47. Спуск всех двенадцати определителей, включая
девять смешанных с отмеченной восьмой точкой. -/
namespace Septic.Diagram
open Filter
open scoped Ultra
variable {ι M : Type} [Field M] {L : Ultrafilter ι} {U W : ι → Form M}
    {x T : ι → Label → M} {z : ι → Row M}
variable {k : Type} [Field k] [Algebra k M] {d : Fin 3 → Derivation k M M} {u : M}

theorem large_determinant (h : determinant (ultraForm L U) ≠ 0) :
    ∀ᶠ s in (L : Filter ι), determinant (U s) ≠ 0 :=
  (germ_nonzero (U := L) (f := fun s => determinant (U s))).mp h

theorem large_mixed {A B : ι → Form M}
    (h : ∀ i j n, i ≠ j →
      determinant ![ultraForm L A i,ultraForm L A j,ultraForm L B n] ≠ 0) :
    ∀ᶠ s in (L : Filter ι), ∀ i j n, i ≠ j →
      determinant ![A s i,A s j,B s n] ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun n => ?_
  by_cases hn : i = j
  · exact Eventually.of_forall fun _ h => (h hn).elim
  exact ((germ_nonzero (U := L) (f := fun s => determinant ![A s i,A s j,B s n])).mp
    (h i j n hn)).mono fun _ hs _ => hs

theorem ultra_jacobian_mu (U W : ι → Form M) (z : ι → Row M) :
    jacobian (Ultra.derivative L ∘ d) (familyMu (ultraForm L U) (ultraForm L W) (ultraTuple L z)) =
      ultraForm L (fun s => jacobian d (familyMu (U s) (W s) (z s))) := by
  funext i l
  exact Ultra.derivative_apply (d l) (fun s => familyMu (U s) (W s) (z s) i)

theorem large_jacobians (h : NonzeroJacobians (Ultra.derivative L ∘ d)
    (ultraForm L U) (ultraForm L W) (ultraTuple L z)) :
    ∀ᶠ s in (L : Filter ι), NonzeroJacobians d (U s) (W s) (z s) := by
  let J := familyJ (ultraForm L U) (ultraForm L W) (ultraTuple L z)
  let μ := familyMu (ultraForm L U) (ultraForm L W) (ultraTuple L z)
  let δ := Ultra.derivative L ∘ d
  have hm : ∀ i j n, i ≠ j → determinant
      ![jacobian δ J i,jacobian δ J j,jacobian δ μ n] ≠ 0 := h.mixed
  unfold δ J μ at hm
  obtain ⟨hj,hs,hr,_⟩ := h
  simp only [ultra_jacobian,ultra_familyS,ultra_familyR,ultra_jacobian_mu] at hj hs hr hm
  filter_upwards [large_determinant hj,large_determinant hs,large_determinant hr,
    large_mixed hm] with s h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

end Septic.Diagram
