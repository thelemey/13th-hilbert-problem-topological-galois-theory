import Septic.CurveConstants

/-! Записки 41 и 42, §8. Одновременный сдвиг семи значений.
Отношение двух разностей восстанавливает непостоянную функцию кривой.
Условие нулевого следа в этом аргументе не требуется. -/
namespace Septic
open IntermediateField Equiv
open scoped IntermediateField

variable {k P : Type} [Field k] [Field P] [Algebra k P] {y : Label → P}

theorem difference_ratio_outside (r : Realizes k y) (hi : Function.Injective y) :
    (y 0 - y 1) / (y 0 - y 2) ∉ (⊥ : IntermediateField k P) := by
  let g : A7 := ⟨swap 2 3 * swap 2 4, (Perm.isThreeCycle_swap_mul_swap_same
    (by decide : (2 : Label) ≠ 3) (by decide : (2 : Label) ≠ 4)
    (by decide : (3 : Label) ≠ 4)).mem_alternatingGroup⟩
  have h₀ : g • (0 : Label) = 0 := by decide
  have h₁ : g • (1 : Label) = 1 := by decide
  have h₂ : g • (2 : Label) = 4 := by decide
  obtain ⟨σ,hσ⟩ := r g
  intro hh
  obtain ⟨a,ha⟩ := mem_bot.mp hh
  have he := σ.commutes a
  rw [ha,map_div₀,map_sub,map_sub,hσ,hσ,hσ,h₀,h₁,h₂] at he
  have hne : y 0 - y 1 ≠ 0 := sub_ne_zero.mpr (hi.ne (by decide))
  rw [div_eq_mul_inv,div_eq_mul_inv] at he
  have hh' : y 4 = y 2 := by simpa using (mul_left_cancel₀ hne he)
  exact (by decide : (4 : Label) ≠ 2) (hi hh')

theorem shifted_ratio {t h : P} (ht : t ≠ 0) :
    ((t*y 0+h) - (t*y 1+h)) / ((t*y 0+h) - (t*y 2+h)) = (y 0-y 1)/(y 0-y 2) := by
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ ht]

variable [CharZero k] [CharZero P] [IsAlgClosed k]

omit [CharZero k] [IsAlgClosed k] in
theorem curve_scaled_zero (D : IntermediateField k P) (hd : Algebra.trdeg k D = 1)
    (hy : ∀ i, y i ∈ D) (t : P) (u : Triple) :
    wedge k ((fun i => t * y i) ∘ u) = 0 := by
  let W := D⟮t⟯
  have he : Algebra.trdeg D W ≤ 1 := by
    have hh := trdeg_generators D ![t]
    have hr : Set.range ![t] = {t} := by
      ext z
      simp [eq_comm]
    rw [hr] at hh
    simpa using hh
  have hw : Algebra.trdeg k W < 3 := by
    rw [← trdeg_add_eq k D,hd]
    exact (add_le_add le_rfl he).trans_lt (by norm_num)
  let v (i : Fin 3) : W := ⟨t * y (u i),W.mul_mem (mem_adjoin_simple_self D t)
    (W.algebraMap_mem (⟨_,hy (u i)⟩ : D))⟩
  apply (wedge_zero_iff_dependent k _).mpr
  intro h
  letI : IsScalarTower k W P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hv : AlgebraicIndependent k v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k W P) h
  exact hw.not_ge (by simpa using hv.cardinalMk_le_trdeg)

omit [CharZero P] in
theorem shift_kills (D : IntermediateField k P) (hd : Algebra.trdeg k D = 1)
    (hy : ∀ i, y i ∈ D) (hi : Function.Injective y) (r : Realizes k y)
    {t h : P} (ht : t ≠ 0) (d : Derivation k P P) (hs : ∀ i, d (t*y i + h) = 0) :
    d (y 0) = 0 ∧ d t = 0 ∧ d h = 0 := by
  let a := (y 0 - y 1) / (y 0 - y 2)
  have ha : a ∈ D := D.div_mem (D.sub_mem (hy 0) (hy 1)) (D.sub_mem (hy 0) (hy 2))
  have hz : d a = 0 := by
    rw [show a = _ from (shifted_ratio (y := y) (h := h) ht).symm]
    change _ ∈ constants d
    exact (constants d).div_mem ((constants d).sub_mem (hs 0) (hs 1))
      ((constants d).sub_mem (hs 0) (hs 2))
  have hu (i : Label) : d (y i) = 0 :=
    curve_killed D hd ha (difference_ratio_outside r hi) d hz _ (hy i)
  have he (i : Label) : y i * d t + d h = 0 := by
    simpa [d.leibniz,hu,smul_eq_mul] using hs i
  have hh : (y 0 - y 1) * d t = 0 := by
    rw [sub_mul,sub_eq_zero]
    exact add_right_cancel ((he 0).trans (he 1).symm)
  have hdt := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hi.ne (by decide)))
  exact ⟨hu 0,hdt,by simpa [hdt] using he 0⟩

theorem curve_shift_ne (D : IntermediateField k P) (hd : Algebra.trdeg k D = 1)
    (hy : ∀ i, y i ∈ D) (hi : Function.Injective y) (r : Realizes k y)
    {t h : P} (ht : t ≠ 0) (rs : Realizes k (fun i => t*y i + h))
    (hw : wedge k ![y 0,t,h] ≠ 0) (hp : Algebra.trdeg k P = 3) (u : Triple) :
    wedge k ((fun i => t*y i + h) ∘ u) ≠ 0 := by
  intro he
  have hh := (triple_criterion rs u).mp ((wedge_zero_iff_dependent k _).mp he)
  obtain ⟨d,hn,hz⟩ := exists_direction _ (hh.trans_eq hp.symm)
  obtain ⟨ha,hb,hc⟩ := shift_kills D hd hy hi r ht d
    (fun i => hz _ (subset_adjoin k _ (Set.mem_range_self i)))
  let v : Fin 3 → constants d := ![⟨y 0,ha⟩,⟨t,hb⟩,⟨h,hc⟩]
  have hv : (constants d).val ∘ v = ![y 0,t,h] := by
    funext j
    fin_cases j <;> rfl
  have ha' := (wedge_ne_iff_independent k _).mp hw
  rw [← hv] at ha'
  have hv' := AlgebraicIndependent.of_comp (constants d).val ha'
  exact (trdeg_constants d hn hp).not_ge (by simpa using hv'.cardinalMk_le_trdeg)

end Septic
