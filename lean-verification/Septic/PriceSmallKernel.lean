import Septic.PricePencil
import Septic.CostFixedDegree

/-! Записка 58. §3. Ограничение на порядок ядра проективного действия подсистемы. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {H : Type} [Group H] [Finite H] {τ : H →* (D ≃ₐ[k] D)}

theorem fixed_function_degree
    (hi : Function.Injective τ) (hf : ∀ g, τ g z = z) :
    Nat.card H ∣ finrank k⟮z⟯ D := by
  let L := fixedField τ.range
  have hl : k⟮z⟯ ≤ L := adjoin_simple_le_iff.mpr ((mem_fixedField_iff _ _).mpr (by
    rintro g ⟨u,rfl⟩
    exact hf u))
  letI : Algebra k⟮z⟯ L := (inclusion hl).toAlgebra
  letI : IsScalarTower k⟮z⟯ L D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he : finrank L D = Nat.card H := (Cost.action_size hi).2
  exact ⟨finrank k⟮z⟯ L,by rw [← he,mul_comm,finrank_mul_finrank]⟩

theorem kernel_bound [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hi : Function.Injective τ)
    {W : Submodule k D} (hw : W ≤ divisorSpace k f) (ha : a ∈ W) (hb : b ∈ W)
    (hn : b ≠ 0) (hl : ∀ c : k, a ≠ c • b)
    (hs : ∀ g : H, ∃ c : k, c ≠ 0 ∧ ∀ x ∈ W, τ g x = c • x) :
    Nat.card H ≤ m := by
  have ht := transcendental_ratio hn hl
  have hf (g : H) : τ g (a/b) = a/b := by
    obtain ⟨c,hc,he⟩ := hs g
    rw [map_div₀,he _ ha,he _ hb,Algebra.smul_def,Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero_iff (algebraMap k D) (algebraMap k D).injective).mpr hc)]
  letI := finite_parameter h.fg h.trdeg ht
  exact (Nat.le_of_dvd finrank_pos (fixed_function_degree hi hf)).trans
    (pencil_degree h hd (hw ha) (hw hb) ht)

end Septic.Price
