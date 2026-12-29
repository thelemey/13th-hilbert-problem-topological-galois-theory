import Septic.EndoRelations

/-! Записка 49, §7. Критерий для линейной комбинации
аддитивных отображений с общей произвольной целью. -/
namespace Septic.SevenRelations

theorem class_tests {V B : Type*} [AddCommGroup V] [AddCommGroup B]
    (v : Label → V) (c : Label → (V →+ B))
    (h : ∀ g : A7, ∑ i, c i (v (g • i)) = 0)
    (hd : ∃ a b, a ≠ b ∧ ∀ j, (c j - c 0) (v a-v b) = 0 → c j = c 0)
    (hs : c 0 (∑ i, v i) = 0 → c 0 = 0) : ∀ j, c j = 0 := by
  obtain ⟨a,b,hab,hdiff⟩ := hd
  obtain ⟨g,hg,hg'⟩ := two 0 4 a b (by decide) hab
  have hconst (j : Label) : c j = c 0 := by
    by_cases hj : j = 0
    · rw [hj]
    obtain ⟨u,hu,hu'⟩ := two 0 1 j 0 (by decide) hj
    have he (r : A7) : ∑ i, c (u • i) (v (g • (r • i))) = 0 := by
      have hh := h (g*r*u⁻¹)
      rw [← Equiv.sum_comp (MulAction.toPerm u)] at hh
      simpa only [MulAction.toPerm_apply,mul_smul,inv_smul_smul] using hh
    have hz := isolate_maps (fun i => v (g • i)) (fun i => c (u • i)) he
    apply hdiff j
    simpa only [hu,hu',hg,hg',AddMonoidHom.sub_apply,map_sub] using hz
  have hh := h 1
  simp only [one_smul,hconst,← map_sum] at hh
  exact fun j => (hconst j).trans (hs hh)

end Septic.SevenRelations
