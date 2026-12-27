import Septic.MappedPencil

/-! Записка 47. Условия общего положения сохраняются
при произвольном расширении поля. -/
namespace Septic.Diagram
variable {M N : Type} [Field M] [Field N] {x T : Label → M}
    {U W : Form M} {z : Row M}

theorem three_only (hw : determinant W ≠ 0) (hi : Function.Injective z)
    (hz : ∀ i, determinant (member U W (z i)) = 0) (r : M) :
    determinant (member U W r) = 0 ↔ ∃ i, z i = r := by
  have hd := cubic_degree U W hw
  rw [← cubic_eval]
  apply full_root_list hi
  · intro hn; simp [hn] at hd
  · exact hd
  · intro i; rw [cubic_eval,hz]

theorem GoodChart.map (h : GoodChart U) (φ : M →+* N) : GoodChart (mapForm φ U) := by
  have he : φ ∘ rowNormal U = rowNormal (mapForm φ U) := normal_map φ _ _
  rw [GoodChart,← he]
  exact ⟨(map_ne_zero _).mpr h.1,by simpa using (map_ne_zero φ).mpr h.2⟩

theorem RegularPencil.map (h : RegularPencil x T U W z) (φ : M →+* N) :
    RegularPencil (φ ∘ x) (φ ∘ T) (mapForm φ U) (mapForm φ W) (φ ∘ z) := by
  have hw : determinant (mapForm φ W) ≠ 0 := by
    rw [determinant_map]
    exact (map_ne_zero _).mpr h.lead
  have hi := φ.injective.comp h.distinct
  refine ⟨?_,by simpa only [map_one,map_zero] using h.left.map φ,
    by simpa only [map_one,map_zero] using h.right.map φ,hw,hi,three_only hw hi ?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← input_det_map]
    exact (map_ne_zero _).mpr h.rank
  · intro i
    rw [Function.comp_apply,← map_member,determinant_map,(h.branches _).mpr ⟨i,rfl⟩,map_zero]
  · intro i
    rw [Function.comp_apply,← map_member]
    exact ⟨(h.charts i).1.map φ,(h.charts i).2.map φ⟩
  · intro i l n hn
    rw [Function.comp_apply,← map_member]
    simpa [separatesPair,mapForm,quad] using (map_ne_zero φ).mpr (h.values i l n hn)
  · rw [← map_base]
    exact (map_ne_zero _).mpr h.resultant
  · rw [← map_minor]
    exact (map_ne_zero _).mpr h.minor
  · intro i
    rw [← map_residual]
    exact φ.injective.ne (h.eighth i)
  · intro i
    rw [← map_familyQ,← map_den_j,← map_residual,← map_den_mu]
    exact ⟨(map_ne_zero _).mpr (h.denominators i).1,(map_ne_zero _).mpr (h.denominators i).2⟩
  · intro i l he
    rw [← map_familyJ,← map_familyJ] at he
    exact h.j_injective (φ.injective he)

end Septic.Diagram
