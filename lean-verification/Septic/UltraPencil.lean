import Septic.GenericUltra
import Septic.RegularExtension

/-! Записка 47. Система семи линейных уравнений, её главный
минор и открытые условия на ветвь в компонентах ультрастепени. -/
namespace Septic.Diagram
open Filter
open scoped Ultra
variable {ι M : Type} [Field M] {L : Ultrafilter ι} {U W : ι → Form M}
    {x T : ι → Label → M} {z : ι → Row M}

def ultraForm (L : Ultrafilter ι) (U : ι → Form M) : Form (Ultra L M) :=
  fun i l => germMap L M (fun s => U s i l)

theorem large_injective {σ : Type} [Finite σ] {f : ι → σ → M}
    (h : Function.Injective (ultraTuple L f)) :
    ∀ᶠ s in (L : Filter ι), Function.Injective (f s) := by
  suffices hh : ∀ᶠ s in (L : Filter ι), ∀ i j, i ≠ j → f s i ≠ f s j by
    exact hh.mono fun s hs i j he => Classical.byContradiction fun hi => hs i j hi he
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hn : i = j
  · exact Eventually.of_forall fun _ h => (h hn).elim
  exact ((large_ne (U := L) (fun s => f s i) (fun s => f s j)).mp (h.ne hn)).mono
    fun _ hs _ => hs

theorem large_block {K : Type} [Field K] {X' Y' : Label → K}
    (φ : (ι → M) →+* K) (hp : ∀ f, φ f ≠ 0 → ∀ᶠ s in (L : Filter ι), f s ≠ 0)
    (hx : ∀ i, φ (fun s => x s i) = X' i) (hy : ∀ i, φ (fun s => T s i) = Y' i)
    (h : (inputBlock X' Y').det ≠ 0) :
    ∀ᶠ s in (L : Filter ι), (inputBlock (x s) (T s)).det ≠ 0 := by
  let X (i : Label) (s : ι) := x s i
  let Y (i : Label) (s : ι) := T s i
  have he : (fun s => (inputBlock (x s) (T s)).det) = (inputBlock X Y).det :=
    funext fun s => by
      let e := Pi.evalRingHom (fun _ : ι => M) s
      have hh := input_det_map e X Y
      simp only [show e ∘ X = x s from rfl,show e ∘ Y = T s from rfl] at hh
      exact hh.symm
  apply hp (fun s => (inputBlock (x s) (T s)).det)
  simp only [he,input_det_map,show φ ∘ X = X' from funext hx,
    show φ ∘ Y = Y' from funext hy]
  exact h

theorem large_fits {a b : ι → M}
    (h : Fits (ultraTuple L x) (ultraTuple L T) (germMap L M a) (germMap L M b) (ultraForm L U)) :
    ∀ᶠ s in (L : Filter ι), Fits (x s) (T s) (a s) (b s) (U s) := by
  have hp : ∀ᶠ s in (L : Filter ι), ∀ i, atPair (U s) (x s i) (T s i) = 0 :=
    eventually_all.mpr fun i => (large_eq (U := L)
      (fun s => atPair (U s) (x s i) (T s i)) 0).mp (h.points i)
  filter_upwards [(large_eq (U := L) (fun s => U s 2 1) a).mp h.first,
    (large_eq (U := L) (fun s => U s 2 2) b).mp h.second,hp] with s h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem large_chart (h : GoodChart (ultraForm L U)) :
    ∀ᶠ s in (L : Filter ι), GoodChart (U s) :=
  ((germ_nonzero (U := L) (f := fun s => rowNormal (U s) 2)).mp h.1).and
    ((germ_nonzero (U := L) (f := fun s => rowNormal (U s) 1 ^ 2 -
      rowNormal (U s) 0 * rowNormal (U s) 2)).mp h.2)

end Septic.Diagram
