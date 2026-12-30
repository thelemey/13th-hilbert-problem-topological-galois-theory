import Septic.CostSimultaneous
import Septic.CostHull

/-! Записка 60. §2. Получение диагональных координат и формулы индексов для любого точного линейного действия. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω P : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    {K E F : IntermediateField k Ω} {u : List ℕ}
    {n : ℕ} {x : Fin n → P} {j : P →ₐ[k] Ω} {τ : A →* (P ≃ₐ[k] P)}
    {ρ : G →* (P ≃ₐ[k] P)} {φ : A →* G}

open Submodule

def LinearAction (ρ : G →* (P ≃ₐ[k] P)) (x : Fin n → P) : Prop :=
  ∀ g i, ρ g (x i) ∈ span k (Set.range x)

omit [Finite G] in
theorem LinearAction.invariant (h : LinearAction ρ x) (g : G) (z : P)
    (hz : z ∈ span k (Set.range x)) : ρ g z ∈ span k (Set.range x) := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz;exact h g i
  | zero => rw [map_zero];exact zero_mem _
  | add z w _ _ hz hw => rw [map_add];exact add_mem hz hw
  | smul a z _ hz => rw [map_smul];exact Submodule.smul_mem _ _ hz

variable [CharZero k] [IsAlgClosed k]

theorem diagonalize (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (h : LinearAction τ x) :
    ∃ y : Fin n → P, AlgebraicIndependent k y ∧ generated k y = ⊤ ∧ Diagonal τ y := by
  let q := Nat.card A
  letI : NeZero q := ⟨Nat.card_pos.ne'⟩
  letI := Fintype.ofFinite A
  obtain ⟨χ⟩ := root_character k q
  have he := weight_span χ h.invariant (fun _ => pow_card_eq_one') univ
  obtain ⟨y,hy,hs⟩ := extract_weights hi.linearIndependent he
  let L := generated k y
  have hm : span k (Set.range y) ≤ L.toSubalgebra.toSubmodule :=
    span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ (inside k y i).property
  have hx (i) : x i ∈ L := hm (by rw [hs];exact subset_span (Set.mem_range_self i))
  have hl : generated k x ≤ L := adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx)
  refine ⟨y,HasseWitt.independent_generators hi hx,eq_top_iff.mpr (ht ▸ hl),
    q,NeZero.ne _,fun a i => ?_⟩
  obtain ⟨r,hr⟩ := (hy i).2 a (mem_univ _)
  rw [map_pow,hr,mul_pow,← map_pow,χ.pow_eq_one,map_one,one_mul]

theorem linear_indices [CharZero Ω] (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hφ : Function.Injective φ) (h : LinearAction (ρ.comp φ) x)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hr : Route E F u) (hf : ∀ b, j b ∈ F) :
    IndexSum A u.sum (extensionDegree (base ρ j) E) := by
  obtain ⟨y,hy,ht',hd⟩ := diagonalize hi ht h
  exact tower_indices hy ht' hu hφ hd he hp hr hf

end Septic.Cost
