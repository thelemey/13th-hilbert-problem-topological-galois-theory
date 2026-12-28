import Septic.AxesOutside

/-! Записка 48, §§6–7. Локальная замена усреднения.
Если у четырёх соседей пара зависима в факторе, то оба
центральных столбца сами лежат в W. -/
namespace Septic
open Module Finset
variable {M : Type} [Field M] {W : Submodule M (Label → M)}
    {S : Finset Label} {v : Label → M} {i : Label}

def switchSigns (S : Finset Label) (v : Label → M) (i : Label) :=
  if i ∈ S then -v i else v i

def BothColumns (W : Submodule M (Label → M)) (v : Label → M) :=
  v ∈ W ∧ (fun i => (v i)⁻¹) ∈ W

theorem pair_switch (S : Finset Label) (v : Label → M) (a b : M) :
    pairColumn (switchSigns S v) a b = switchSigns S (pairColumn v a b) := by
  funext j
  by_cases h : j ∈ S <;> simp [pairColumn,switchSigns,h,add_comm]

theorem pair_zero {a b : M} (hn : v i ≠ 0) (he : pairColumn v a b i = 0) :
    b = -a * v i^2 := by
  unfold pairColumn at he
  field_simp at he
  linear_combination he

theorem drop_outside [CharZero M] (hn : v i ≠ 0)
    (ho : W.mkQ (axisVector M i) ∉ LinearMap.range (pairProjection W v))
    (hd : DropsPair W (switchSigns {i} v)) :
    v - v i^2 • (fun l => (v l)⁻¹) ∈ W := by
  obtain ⟨a,b,hab,hm⟩ := hd
  rw [pair_switch] at hm
  let w := pairColumn v a b
  have he : w - switchSigns {i} w = (2*w i) • axisVector M i := by
    funext l
    by_cases hl : l = i
    · subst l;simp [switchSigns,axisVector];ring
    · simp [switchSigns,hl,axisVector,Pi.single_eq_of_ne]
  have hz : w i = 0 := by
    by_contra hh
    apply ho
    have hu : W.mkQ w ∈ LinearMap.range (pairProjection W v) := ⟨![a,b],rfl⟩
    have hv : W.mkQ (switchSigns {i} w) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hm
    have ht : (2*w i) • W.mkQ (axisVector M i) ∈ LinearMap.range (pairProjection W v) := by
      rw [← map_smul,← he,map_sub,hv,sub_zero]
      exact hu
    simpa only [inv_smul_smul₀ (mul_ne_zero (two_ne_zero (α := M)) hh)]
      using (LinearMap.range (pairProjection W v)).smul_mem (2*w i)⁻¹ ht
  have hw : w ∈ W := by
    rw [hz,mul_zero,zero_smul,sub_eq_zero] at he
    exact he.symm ▸ (show switchSigns {i} w ∈ W from hm)
  have hb := pair_zero hn hz
  have ha : a ≠ 0 := fun e => (hab.resolve_left (not_not.mpr e)) (by simp [hb,e])
  have hf : w = a • (v - v i^2 • (fun l => (v l)⁻¹)) := by
    funext l
    simp [w,pairColumn,hb];ring
  rw [hf] at hw
  simpa only [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hw

theorem four_changes [CharZero M] (h : NoShortVector W) (hs : 4 ≤ S.card)
    (hn : ∀ l, v l ≠ 0) (hi : Function.Injective (fun l => v l^2))
    (hd : ∀ l ∈ S, DropsPair W (switchSigns {l} v)) : BothColumns W v := by
  obtain ⟨a,ha,b,hb,hab,oa,ob⟩ := h.outside hs v
  have ua := drop_outside (hn a) oa (hd a ha)
  have ub := drop_outside (hn b) ob (hd b hb)
  have hh := W.sub_mem ua ub
  rw [sub_sub_sub_cancel_left,← sub_smul] at hh
  have he : v b^2-v a^2 ≠ 0 := sub_ne_zero.mpr (fun e => hab (hi e.symm))
  have hw : (fun l => (v l)⁻¹) ∈ W := by
    have hm := W.smul_mem (v b^2-v a^2)⁻¹ hh
    rw [inv_smul_smul₀ he] at hm
    exact hm
  have hv := W.add_mem ua (W.smul_mem (v a^2) hw)
  rw [sub_add_cancel] at hv
  exact ⟨hv,hw⟩

end Septic
