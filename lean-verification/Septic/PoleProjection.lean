import Septic.SimplePoles

/-! Записка 43, §4. Вектор с трансцендентным полюсом не принадлежит
линейной оболочке любых пяти столбцов над меньшим полем, даже если
коэффициенты линейной комбинации выбираются в большем поле. -/
namespace Septic
open Finset
variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem pole_projection {t : Label → F} (hi : Function.Injective t)
    {p : M} (hp : Transcendental F p) (v : Fin 5 → Label → F)
    {a : M} {b : Fin 5 → M} (he : ∀ i, a * (algebraMap F M (t i) - p)⁻¹ =
      ∑ j, b j * algebraMap F M (v j i)) : a = 0 := by
  obtain ⟨c,hc,hv⟩ := annihilator_five v
  apply (mul_eq_zero.mp _).resolve_right (pole_ne hi hc hp)
  rw [mul_sum]
  calc
    _ = ∑ i, ∑ j, b j * algebraMap F M (c i * v j i) := by
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm,he i,mul_sum]
      apply sum_congr rfl
      intros
      rw [map_mul,mul_left_comm]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      rw [← mul_sum,← map_sum,hv,map_zero,mul_zero]

theorem pole_over_field {k : Type} [Field k] [Algebra k M] (D : IntermediateField k M)
    {t b e : Label → M} (hi : Function.Injective t)
    (ht : ∀ i, t i ∈ D) (hb : ∀ i, b i ∈ D) (he : ∀ i, e i ∈ D)
    {p : M} (hp : Transcendental D p) {a B C U V W : M}
    (h : ∀ i, a * (t i - p)⁻¹ = B*b i + C*e i + U + V*t i + W*t i^2) : a = 0 := by
  let t' (i : Label) : D := ⟨t i,ht i⟩
  let b' (i : Label) : D := ⟨b i,hb i⟩
  let e' (i : Label) : D := ⟨e i,he i⟩
  have hj : Function.Injective t' := fun _ _ h' => hi (congrArg D.val h')
  apply pole_projection hj hp ![b',e',fun _ => 1,t',fun i => (t' i)^2]
    (b := ![B,C,U,V,W])
  intro i
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,map_pow,map_one,mul_one]
  rw [← add_assoc,← add_assoc,← add_assoc]
  exact h i

end Septic
