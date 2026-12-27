import Septic.SquareKernel
import Septic.TraceBasis

/-! Записка 41, §10. Абстрактная трёхмерная плоскость с различным
поведением двух пересечений. Реализуемость в качестве образа
дифференцирований не предполагается. -/
namespace Septic
open Module Submodule

variable {E A : Type} [Field E] [Field A] [Algebra E A] {x : A}

theorem even_plane_rank (hd : (minpoly E x).natDegree = 7) :
    finrank E (quadPlane E (x^2)) = 3 := by
  let f : Fin 3 → Fin 7 := ![0,2,4]
  have hi := linearIndependent_pow (K := E) x
  rw [hd] at hi
  have hh := hi.comp f (by unfold f; decide)
  have he : Set.range ((fun i : Fin 7 => x^i.val) ∘ f) = ({1,x^2,(x^2)^2} : Set A) := by
    ext z
    simp only [Set.mem_range,Function.comp_apply,Set.mem_insert_iff,Set.mem_singleton_iff]
    rw [Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_succ]
    simp [f,eq_comm,← pow_mul]
  have hn := finrank_span_eq_card hh
  rw [he,Fintype.card_fin] at hn
  exact hn

theorem even_plane_disjoint (hd : (minpoly E x).natDegree = 7) :
    quadPlane E (x^2) ⊓ oddPlane E x = ⊥ := by
  have hi := linearIndependent_pow (K := E) x
  rw [hd] at hi
  have hn : x ≠ 0 := by
    intro he
    exact hi.ne_zero 1 (by simp [he])
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨a,b,c,h⟩ := (mem_three_span E _ _ _ _).mp hz.1
  obtain ⟨u,v,w,h'⟩ := (mem_three_span E _ _ _ _).mp ((mul_mem_plane E hn z).mpr hz.2)
  let t : Fin 7 → E := ![-u,a,-v,b,-w,c,0]
  have he : ∑ i : Fin 7, t i • x^i.val = 0 := by
    rw [h] at h'
    simp [Fin.sum_univ_succ,t,Algebra.smul_def]
    linear_combination h'
  have ht := Fintype.linearIndependent_iff.mp hi t he
  have ha : a = 0 := ht 1
  have hb : b = 0 := ht 3
  have hc : c = 0 := ht 5
  rw [Submodule.mem_bot]
  simp [h,ha,hb,hc]

theorem plane_example [FiniteDimensional E A] (ha : finrank E A = 7)
    (hx : x ∉ (⊥ : IntermediateField E A)) :
    let T := quadPlane E (x^2)
    finrank E T = 3 ∧ T ⊓ quadPlane E x ≠ ⊥ ∧ T ⊓ oddPlane E x = ⊥ := by
  intro T
  have hd := generates_seven E ha hx
  refine ⟨even_plane_rank hd,?_,even_plane_disjoint hd⟩
  apply (Submodule.ne_bot_iff _).mpr
  exact ⟨1,⟨subset_span (by simp),subset_span (by simp)⟩,one_ne_zero⟩

end Septic
