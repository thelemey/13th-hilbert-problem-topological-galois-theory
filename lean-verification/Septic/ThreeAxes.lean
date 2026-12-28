import Septic.UniformSigns
import Septic.LogMotion

/-! Записка 48, §6. Ни один ненулевой элемент инвариантного
четырёхмерного пространства не поддержан на трёх метках.
Следовательно, образы любых трёх координатных векторов в факторе
линейно независимы. -/
namespace Septic
open Module Finset
variable {M : Type} [Field M] {W : Submodule M (Label → M)} {S : Finset Label}

def AxisMotion (W : Submodule M (Label → M)) : Prop :=
  ∀ g : A7, ∃ τ : M ≃+* M, ∀ w ∈ W, ∃ u ∈ W, ∀ i, u (g • i) = τ (w i)

def NoShortVector (W : Submodule M (Label → M)) : Prop :=
  ∀ S : Finset Label, S.card ≤ 3 → ∀ w ∈ W, (∀ i ∉ S, w i = 0) → w = 0

theorem independent_on_support (v : S → W)
    (hn : ∀ i : S, (v i : Label → M) i ≠ 0)
    (hv : ∀ i j : S, j ≠ i → (v i : Label → M) j = 0) :
    LinearIndependent M v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg W.subtype hc
  rw [map_sum,map_zero] at he
  have hi := congrFun he (i : Label)
  simp only [LinearMap.map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Submodule.subtype_apply,Pi.zero_apply] at hi
  rw [Fintype.sum_eq_single i (fun j hj => by rw [hv j i (Ne.symm hj),mul_zero])] at hi
  exact (mul_eq_zero.mp hi).resolve_right (hn i)

theorem AxisMotion.no_short (h : AxisMotion W) (hd : finrank M W = 4) :
    NoShortVector W := by
  intro S hs w hw he
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change w i ≠ 0 at hi
  have hmem : i ∈ S := by by_contra hh;exact hi (he i hh)
  let T := S.erase i
  have ht : T.card ≤ 2 := by
    rw [show T = S.erase i from rfl,card_erase_of_mem hmem];omega
  have hex (j : (Tᶜ : Finset Label)) :
      ∃ u : W, (u : Label → M) j ≠ 0 ∧
        ∀ l : (Tᶜ : Finset Label), l ≠ j → (u : Label → M) l = 0 := by
    obtain ⟨g,hg,hT⟩ := move_marked_labels (by omega : T.card ≤ 3) (A := T) (B := T)
      rfl rfl (notMem_erase i S) (mem_compl.mp j.property)
    obtain ⟨τ,hτ⟩ := h g
    obtain ⟨u,hu,hu'⟩ := hτ w hw
    refine ⟨⟨u,hu⟩,?_,fun l hl => ?_⟩
    · change u j ≠ 0
      rw [← hg,hu']
      exact (map_ne_zero_iff τ τ.injective).mpr hi
    · obtain ⟨a,ha⟩ := (MulAction.toPerm g).surjective (l : Label)
      change g • a = (l : Label) at ha
      have ha' : a ∉ S := by
        intro hm
        have hai : a ≠ i := fun e => hl (Subtype.ext (ha.symm.trans (e ▸ hg)))
        apply mem_compl.mp l.property
        rw [← ha,← hT]
        exact mem_image_of_mem _ (mem_erase.mpr ⟨hai,hm⟩)
      change u l = 0
      rw [← ha,hu',he a ha',map_zero]
  choose v hv hv' using hex
  have hu := (independent_on_support v hv hv').fintype_card_le_finrank
  rw [Fintype.card_coe,card_compl,hd,Fintype.card_fin] at hu
  omega

end Septic
