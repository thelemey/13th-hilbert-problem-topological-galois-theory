import Septic.CurveIndexLiftIndex
import Septic.CurveIndexLiftWords

/-! Записка 04. §2, лемма 3. Перенос таблицы умножения с независимых слов на их линейные представители. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}

theorem table_subgroup [Finite G] {I : Type} {w : I → G} (h : 1 ∈ Set.range w)
    (b : I → I → I) (hb : ∀ i j, w (b i j) = w i * w j) :
    ∃ H : Subgroup G, (H : Set G) = Set.range w := by
  let D : Submonoid G := {
    carrier := Set.range w
    one_mem' := h
    mul_mem' := by
      rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact ⟨b i j,hb i j⟩ }
  refine ⟨{ toSubmonoid := D, inv_mem' := ?_ },rfl⟩
  intro g hg
  obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr
    (Subgroup.inv_mem _ (Subgroup.mem_zpowers g))
  exact hi ▸ D.pow_mem hg i

theorem HasMultiplier.table [Finite G] [Nontrivial V] (ha : HasMultiplier A c)
    {I : Type} [Finite I] {w : I → G} {U : I → V ≃ₗ[k] V}
    (hi : Function.Injective w) (h : 1 ∈ Set.range w)
    (b : I → I → I) (hb : ∀ i j, w (b i j) = w i * w j)
    (hu : ∀ i j, U (b i j) = U i * U j)
    (hr : ∀ i, Represents A (w i) (U i)) :
    MultiplierKilled c (Nat.card G / Nat.card I) := by
  obtain ⟨H,hH⟩ := table_subgroup h b hb
  let e : I ≃ H := Equiv.ofBijective (fun i => (⟨w i,by
    change w i ∈ (H : Set G)
    rw [hH]
    exact Set.mem_range_self i⟩ : H)) (by
      refine ⟨fun i j he => hi (congrArg Subtype.val he),fun z => ?_⟩
      have hh : z.val ∈ Set.range w := hH ▸ z.property
      obtain ⟨i,hi⟩ := hh
      exact ⟨i,Subtype.ext hi⟩)
  have he (i j) : e (b i j) = e i * e j := Subtype.ext (hb i j)
  let ρ : H →* (V ≃ₗ[k] V) := MonoidHom.mk' (U ∘ e.symm) (by
    intro x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    simp only [Function.comp_apply,← he,e.symm_apply_apply,hu])
  have ht (z : H) : Represents A z (ρ z) := by
    obtain ⟨i,rfl⟩ := e.surjective z
    change Represents A (w i) (U (e.symm (e i)))
    rw [e.symm_apply_apply]
    exact hr i
  rw [Nat.card_congr e,← H.index_mul_card,Nat.mul_div_cancel _ Nat.card_pos]
  exact ha.index_of_rep ht

end Septic.CurveIndex
