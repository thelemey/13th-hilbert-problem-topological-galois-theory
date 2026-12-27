import Septic.RegularPencil
import Septic.OrderedPlace

/-! Записка 47, §§4–6. Перенос всех двенадцати определителей
на общую септику с произвольно упорядоченными корнями. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open IntermediateField Sample

theorem permute_labels (hx : RootLabels a b c x) (e : Equiv.Perm Label) :
    RootLabels a b c (x ∘ e) := by
  refine ⟨hx.inj.comp e.injective,fun i => hx.roots _,fun u hu => ?_⟩
  obtain ⟨i,hi⟩ := hx.all u hu
  exact ⟨e.symm i,by simpa using hi⟩

theorem generic_pencil [CharZero k] [CharZero M] [IsAlgClosed M]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (E : IntermediateField k M) (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hm : ∀ i, x i ∈ E) (ht : IsTranscendenceBasis E T) :
    (∃ d : Fin 3 → Derivation k M M, Directions d a b c T) ∧
    ∀ d : Fin 3 → Derivation k M M, Directions d a b c T →
      ∃ U W z, RegularPencil x T U W z ∧ NonzeroJacobians d U W z := by
  have hu : Set.range ![a,b,c] ⊆ Set.range (algebraMap E M) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨⟨a,ha⟩,rfl⟩
    · exact ⟨⟨b,hb⟩,rfl⟩
    · exact ⟨⟨c,hc⟩,rfl⟩
  refine ⟨sample_directions (hi.sumElim_of_tower hu ht.1),fun d hd => ?_⟩
  obtain ⟨V,j,e,h⟩ := ordered_place (sample_independent hi hu ht.1) hx ht
    (fun i => ⟨⟨_,hm i⟩,rfl⟩) ⟨⟨_,ha⟩,rfl⟩ ⟨⟨_,hb⟩,rfl⟩ ⟨⟨_,hc⟩,rfl⟩
  have he : Directions d a b c (T ∘ e) := ⟨hd.normalized,fun i l => hd.stationary i (e l)⟩
  have hr := permute_labels hx e
  obtain ⟨U,W,hp⟩ := h.pencil he hr
  obtain ⟨z,hz⟩ := hp.lift
  exact ⟨U,W,z,(hz.regular hp h he hr).reorder e,hz.jacobians hp⟩

end Septic.Diagram
