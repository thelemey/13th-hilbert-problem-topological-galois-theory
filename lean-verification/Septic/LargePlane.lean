import Septic.UltraPencil
import Septic.PlaneNormals

/-! Записка 47. Девять требований на градиенты в компонентах.
Конечность числа условий обеспечивает их одновременность. -/
namespace Septic.Diagram
open Filter
open scoped Ultra
variable {ι M : Type} [Field M] {L : Ultrafilter ι} {U W : ι → Form M}
    {x T : ι → Label → M} {z : ι → Row M}
variable {k : Type} [Field k] [Algebra k M] {d : Fin 3 → Derivation k M M} {u : M}

theorem large_pairs {L : Ultrafilter ι} {f : ι → Fin 3 → Fin 3 → M}
    (h : ∀ i j, i ≠ j → germMap L M (fun s => f s i j) ≠ 0) :
    ∀ᶠ s in (L : Filter ι), ∀ i j, i ≠ j → f s i j ≠ 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hn : i = j
  · exact Eventually.of_forall fun _ h => (h hn).elim
  exact (germ_nonzero.mp (h i j hn)).mono fun _ hs _ => hs

theorem large_pairing {A : ι → Form M} {g : ι → Row M}
    (h : ∀ i, pairing (ultraTuple L g) (ultraForm L A i) ≠ 0) :
    ∀ᶠ s in (L : Filter ι), ∀ i, pairing (g s) (A s i) ≠ 0 :=
  eventually_all.mpr fun i => (germ_nonzero (U := L)
    (f := fun s => pairing (g s) (A s i))).mp (h i)

theorem large_normals {A : ι → Form M} {g : ι → Row M}
    (h : ∀ i j, i ≠ j → pairing (ultraTuple L g) (normal (ultraForm L A i) (ultraForm L A j)) ≠ 0) :
    ∀ᶠ s in (L : Filter ι), ∀ i j, i ≠ j → pairing (g s) (normal (A s i) (A s j)) ≠ 0 :=
  large_pairs (L := L) (f := fun s i j => pairing (g s) (normal (A s i) (A s j))) h

theorem ultra_familyS (U W : ι → Form M) (z : ι → Row M) :
    familyS (Ultra.derivative L ∘ d) (ultraForm L U) (ultraForm L W) (ultraTuple L z) =
      ultraForm L (fun s => familyS d (U s) (W s) (z s)) := by
  funext i l; fin_cases l <;> rfl

theorem ultra_familyR (U W : ι → Form M) (z : ι → Row M) :
    familyR (Ultra.derivative L ∘ d) (ultraForm L U) (ultraForm L W) (ultraTuple L z) =
      ultraForm L (fun s => familyR d (U s) (W s) (z s)) := by
  funext i l; fin_cases l <;> rfl

theorem ultra_jacobian (U W : ι → Form M) (z : ι → Row M) :
    jacobian (Ultra.derivative L ∘ d) (familyJ (ultraForm L U) (ultraForm L W) (ultraTuple L z)) =
      ultraForm L (fun s => jacobian d (familyJ (U s) (W s) (z s))) := by
  funext i l
  exact Ultra.derivative_apply (d l) (fun s => familyJ (U s) (W s) (z s) i)

theorem large_plane (h : OnPlane (Ultra.derivative L ∘ d) (algebraMap M (Ultra L M) u)
    (ultraForm L U) (ultraForm L W) (ultraTuple L z)) :
    ∀ᶠ s in (L : Filter ι), OnPlane d u (U s) (W s) (z s) := by
  obtain ⟨hs,hr,hj⟩ := h
  have he : gradientRow (Ultra.derivative L ∘ d) (algebraMap M (Ultra L M) u) =
      ultraTuple L (fun _ => gradientRow d u) := rfl
  simp only [he,ultra_familyS,ultra_familyR,ultra_jacobian] at hs hr hj
  filter_upwards [large_pairing hs,large_pairing hr,large_normals hj] with s h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Septic.Diagram
