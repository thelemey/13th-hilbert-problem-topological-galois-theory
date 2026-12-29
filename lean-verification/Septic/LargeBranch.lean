import Septic.ControlBranch
import Septic.PencilOpen

/-! Записка 49, предложение 3. Спуск свидетелей ранга трёх
промежуточных конфигураций из ультрастепени. -/
namespace Septic.Control
open Filter Diagram
open scoped Ultra
variable {ι k M : Type} [Field k] [Field M] [Algebra k M] {L : Ultrafilter ι}
    {d : Fin 3 → Derivation k M M} {t : ι → Label → M} {U W A : ι → Form M} {z : ι → Row M}

set_option maxHeartbeats 650000 in
theorem large_branch (h : Branch (Ultra.derivative L ∘ d) (ultraTuple L t) (ultraForm L A)) :
    ∀ᶠ s in (L : Filter ι), Branch d (t s) (A s) := by
  obtain ⟨P,Q,I,hc,hne,hw,hi,hI⟩ := h
  obtain ⟨p,rfl⟩ := germ_surjective L M P
  obtain ⟨q,rfl⟩ := germ_surjective L M Q
  let y (s) := criticalImage (p s) (q s) (t s)
  have hl := (germ_nonzero (U := L) (f := p)).mp hc.left
  have hr := (germ_nonzero (U := L) (f := q)).mp hc.right
  have hp := (large_eq (U := L) (fun s => chart (A s) 0) (fun s => (p s*q s)⁻¹)).mp hc.product
  have hs := (large_eq (U := L) (fun s => chart (A s) 1) (fun s => ((p s)⁻¹+(q s)⁻¹)/2)).mp hc.sum
  have hn := (large_ne (U := L) p q).mp hne
  have ht := eventually_all.mpr fun i =>
    (germ_nonzero (U := L) (f := fun s => t s i - q s)).mp (hw i)
  have hj := large_injective (L := L) (f := y) hi
  have hd := large_determinant (L := L)
    (U := fun s => Diagram.jacobian d (normalized (y s) ∘ I)) hI
  filter_upwards [hl,hr,hp,hs,hn,ht,hj,hd] with s l r a b n w j e
  exact ⟨p s,q s,I,⟨l,r,a,b⟩,n,w,j,e⟩

theorem large_branches (h : Branches (Ultra.derivative L ∘ d) (ultraTuple L t)
    (ultraForm L U) (ultraForm L W) (ultraTuple L z)) :
    ∀ᶠ s in (L : Filter ι), Branches d (t s) (U s) (W s) (z s) :=
  eventually_all.mpr fun n => large_branch (A := fun s => member (U s) (W s) (z s n)) (h n)

end Septic.Control
