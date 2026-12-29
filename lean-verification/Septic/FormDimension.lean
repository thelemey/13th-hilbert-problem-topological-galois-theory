import Septic.FormGap

/-! Записка 49, §7. Пространство регулярных форм
инъективно отображается в пространство координат по лакунам. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

theorem regular_sum {ι : Type} [Fintype ι] {u : ι → M}
    (hu : ∀ i, RegularForm d (u i)) (c : ι → F) : RegularForm d (∑ i, c i • u i) := by
  intro v hv
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def,map_mul]
  exact (mul_le_of_le_one_left (WithZero.zero_le _) (hv.2 _)).trans (hu i v hv)

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
include h hd

theorem CurveField.form_coordinates (hv : CurvePlace F v) :
    ∃ L : M →ₗ[F] ({i | IsGap F v i} → F), ∀ a : M, RegularForm d a → L a = 0 → a = 0 := by
  obtain ⟨f,hf⟩ := h.local_functional hv
  let t := localParameter v
  let b (i : ℕ) := d t * t^((i:ℤ)-1)
  let L (i : ℕ) := f.comp (LinearMap.mulLeft F (b i)⁻¹)
  refine ⟨LinearMap.pi (fun i : {i | IsGap F v i} => L i.val),?_⟩
  intro a ha he
  by_contra hn
  have hh := ha.order hv hn
  let n := (placeOrder v a - placeOrder v (d t) + 1).toNat
  have ho : placeOrder v a - placeOrder v (d t) = (n:ℤ)-1 := by
    change placeOrder v (d t) ≤ _ at hh
    unfold n
    omega
  have hg : IsGap F v n := ha.gap h hd hv hn ho
  have hz : L n a = 0 := congrFun he ⟨n,hg⟩
  have ht : UniformizerAt v t := hv.parameter
  have h₀ := h.uniformizer_ne hv ht hd
  have h₁ := zpow_ne_zero ((n:ℤ)-1) ht.1
  have hb : b n ≠ 0 := mul_ne_zero h₀ h₁
  apply hf ((b n)⁻¹*a) _ hz
  apply val_one_of_order (mul_ne_zero (inv_ne_zero hb) hn)
  rw [order_mul _ (inv_ne_zero hb) hn,inv_order]
  unfold b
  rw [order_mul _ h₀ h₁,order_zpow,ht.2]
  omega

theorem CurveField.forms_le {ι : Type} [Fintype ι] {u : ι → M}
    (hu : ∀ i, RegularForm d (u i)) (hi : LinearIndependent F u) :
    Fintype.card ι ≤ gapGenus F M := by
  obtain ⟨v,hv⟩ := h.has_place
  obtain ⟨L,hL⟩ := h.form_coordinates hd hv
  letI := (h.finite_gaps hv).fintype
  have hh : LinearIndependent F (fun i => L (u i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he
    apply Fintype.linearIndependent_iff.mp hi c
    apply hL _ (regular_sum hu c)
    simpa only [map_sum,map_smul] using he
  have he := hh.fintype_card_le_finrank
  rw [Module.finrank_pi] at he
  rw [h.genus_eq hv,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact he

end Septic
