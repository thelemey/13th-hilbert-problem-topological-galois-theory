import Septic.FreeGradient

/-! Записка 47, §§6–7. При свободных правых координатах
все три ветви удовлетворяют условиям на заданной плоскости. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open IntermediateField Sample

theorem free_planes [CharZero k] [CharZero M] [IsAlgClosed M] {u : M}
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (E : IntermediateField k M) (he : Algebra.trdeg k E = 3)
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hm : ∀ i, x i ∈ E)
    (ht : IsTranscendenceBasis E T) (hu : u ∈ E) (hn : Transcendental k u) :
    IsTranscendenceBasis k (Sum.elim T ![a,b,c]) ∧
    ∃ d : Fin 3 → Derivation k M M, ∃ U W z, Directions d a b c T ∧
      RegularPencil x T U W z ∧ NonzeroJacobians d U W z ∧ OnPlane d u U W z := by
  have hp (i) : ![a,b,c] i ∈ E := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hg : Set.range ![a,b,c] ⊆ Set.range (algebraMap E M) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,hp i⟩,rfl⟩
  have hv : IsTranscendenceBasis k (Sum.elim T ![a,b,c]) := by
    apply (hi.sumElim_of_tower hg ht.1).isTranscendenceBasis_of_trdeg_le_of_finite
    rw [← trdeg_add_eq k E,he,← ht.cardinalMk_eq_trdeg]
    simp [Label]
    norm_num
  have hg' : Set.range ![u] ⊆ Set.range (algebraMap E M) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    exact ⟨⟨u,hu⟩,rfl⟩
  have hv' := (algebraicIndependent_iff_transcendental.mpr hn).sumElim_of_tower hg' ht.1
  obtain ⟨⟨d,hd⟩,H⟩ := generic_pencil hi hx E ha hb hc hm ht
  obtain ⟨U,W,z,h,hj⟩ := H d hd
  exact ⟨hv,d,U,W,z,hd,h,hj,(h.orbit E hu hm hx.inj hp ht hv hd).onPlane hj
    (free_gradient hv hd hv')⟩

end Septic.Diagram
