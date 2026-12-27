import Septic.SampleDirections
import Septic.DiagramFitMatch

/-! Записка 47. Согласованные образующие общего и численного пучков. -/
namespace Septic.Diagram.Sample
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M}

theorem fits_left : Fits roots t 1 0 leftForm :=
  ⟨free_entries.1,free_entries.2.1,left_at_pairs⟩

theorem fits_right : Fits roots t 0 1 rightForm :=
  ⟨free_entries.2.2.1,free_entries.2.2.2,right_at_pairs⟩

structure PencilAt (V : ValuationSubring M) (j : F →+* Resid V)
    (d : Fin 3 → Derivation k M M) (x T : Label → M) (U W : Form M) : Prop where
  block : (inputBlock x T).det ≠ 0
  left : Fits x T 1 0 U
  right : Fits x T 0 1 W
  left_data : FormMatch V j d U leftForm
  right_data : FormMatch V j d W rightForm

theorem AtSample.pencil (h : AtSample V j a b c x T) (hd : Directions d a b c T)
    (hx : RootLabels a b c x) : ∃ U W, PencilAt V j d x T U W := by
  have hu := h.root_jets hd hx
  have hv := h.target_jets hd
  obtain ⟨hn,U,hu',hu''⟩ := fits_match_of_inverse hu hv (N := Matrix.of leftInverse)
    inverse_block JetMatch.one JetMatch.zero fits_left
  obtain ⟨_,W,hv',hv''⟩ := fits_match_of_inverse hu hv (N := Matrix.of leftInverse)
    inverse_block JetMatch.zero JetMatch.one fits_right
  exact ⟨U,W,hn,hu',hv',hu'',hv''⟩

end Septic.Diagram.Sample
