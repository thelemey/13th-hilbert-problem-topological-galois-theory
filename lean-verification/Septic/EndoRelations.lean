import Septic.SevenRelations

/-! Записка 49, §7. Критерий для семи точек с коэффициентами
в группе аддитивных отображений. Допускаются разные источник
и цель и произвольная проверка зануления по модулю постоянных. -/
namespace Septic.SevenRelations

theorem isolate_maps {V B : Type*} [AddCommGroup V] [AddCommGroup B]
    (v : Label → V) (c : Label → (V →+ B))
    (h : ∀ g : A7, ∑ i, c i (v (g • i)) = 0) :
    (c 0 - c 1) (v 0 - v 4) = 0 := by
  let L (g : A7) := ∑ i, c i (v (g • i))
  have he : (c 0 - c 1) (v 0 - v 4) = L 1 - L s - L t + L (t*s) := by
    have hu (g : A7) : L g =
        c 0 (v (g • 0)) + c 1 (v (g • 1)) + c 2 (v (g • 2)) +
        c 3 (v (g • 3)) + c 4 (v (g • 4)) + c 5 (v (g • 5)) + c 6 (v (g • 6)) := by
      simp [L,Label,Fin.sum_univ_succ,add_assoc]
    rw [hu,hu,hu,hu,AddMonoidHom.sub_apply,map_sub,map_sub]
    simp only [one_smul,mul_smul]
    have hs : ∀ i : Fin 7, s • i = ![1,0,3,2,4,5,6] i := by decide
    have ht : ∀ i : Fin 7, t • i = ![4,1,2,3,0,6,5] i := by decide
    simp [hs,ht]
    abel
  rw [he,show L 1 = 0 from h _,show L s = 0 from h _,show L t = 0 from h _,
    show L (t*s) = 0 from h _]
  simp

theorem endo_tests {V B : Type*} [AddCommGroup V] [AddCommGroup B]
    (v : Label → V) (c : Label → (V →+ V)) (d : V →+ B)
    (h : ∀ g : A7, d (∑ i, c i (v (g • i))) = 0)
    (hd : ∃ a b, a ≠ b ∧ ∀ j, d ((c j - c 0) (v a-v b)) = 0 → c j = c 0)
    (hs : d (c 0 (∑ i, v i)) = 0 → c 0 = 0) : ∀ j, c j = 0 := by
  obtain ⟨a,b,hab,hdiff⟩ := hd
  obtain ⟨g,hg,hg'⟩ := two 0 4 a b (by decide) hab
  have hconst (j : Label) : c j = c 0 := by
    by_cases hj : j = 0
    · rw [hj]
    obtain ⟨u,hu,hu'⟩ := two 0 1 j 0 (by decide) hj
    have he (r : A7) : ∑ i, (d.comp (c (u • i))) (v (g • (r • i))) = 0 := by
      have hh := h (g*r*u⁻¹)
      rw [← Equiv.sum_comp (MulAction.toPerm u),map_sum] at hh
      simpa only [MulAction.toPerm_apply,mul_smul,inv_smul_smul,AddMonoidHom.comp_apply] using hh
    have hz := isolate_maps (fun i => v (g • i)) (fun i => d.comp (c (u • i))) he
    apply hdiff j
    simpa only [hu,hu',hg,hg',AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,map_sub] using hz
  have hh := h 1
  simp only [one_smul,hconst,← map_sum] at hh
  exact fun j => (hconst j).trans (hs hh)

end Septic.SevenRelations
