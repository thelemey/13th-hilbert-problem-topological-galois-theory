import Septic.CurveIndexFreePair
import Mathlib.Algebra.Module.Submodule.Union

/-! Записка 04. §7. Выбор двух сечений над меньшим полем без общих нулей. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable {ι : Type} {p : G →* Equiv.Perm ι} {x : ι → D}
variable {F₀ : Type} [Field F₀] [Algebra F₀ k] [Algebra F₀ D] [IsScalarTower F₀ k D] {b : D}

noncomputable def vanishingAt (f : Valuation D ℤᵐ⁰ → ℤ) (w : Point k D) : Submodule k D where
  carrier := {a | w.val a < WithZero.exp (f w.val)}
  zero_mem' := by
    change w.val 0 < _
    rw [map_zero]
    exact lt_of_le_of_ne zero_le' WithZero.exp_ne_zero.symm
  add_mem' := fun hx hy => w.val.map_add_lt hx hy
  smul_mem' a x hx := by
    change w.val (a • (x : D)) < _
    rw [Algebra.smul_def,map_mul]
    exact (mul_le_of_le_one_left zero_le' (w.property.2 _)).trans_lt hx

variable {V : Type} [AddCommGroup V] [Module F₀ V] [Infinite F₀]
    {L : V →ₗ[F₀] D}

theorem avoid_set (hl : ∀ a, L a ∈ divisorSpace k f)
    (hu : ∀ w : Point k D, ∃ a, AtBound f w (L a))
    (S : Finset (Point k D)) : ∃ a, ∀ w ∈ S, AtBound f w (L a) := by
  let W := fun w : Point k D => ((vanishingAt f w).restrictScalars F₀).comap L
  have hn (w : S) : W w.val ≠ ⊤ := by
    obtain ⟨a,ha⟩ := hu w.val
    intro ht
    have hh : a ∈ W w.val := by rw [ht];trivial
    exact (ne_of_lt (show w.val.val (L a) < WithZero.exp (f w.val.val) from hh)) ha
  obtain ⟨a,ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun w : S => W w.val) hn
  exact ⟨a,fun w hw => le_antisymm (hl a w) (le_of_not_gt (ha ⟨w,hw⟩))⟩

theorem choose_pair [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hd : Degree k f m) (hp : 0 < m)
    (hl : ∀ a, L a ∈ divisorSpace k f)
    (hu : ∀ w : Point k D, ∃ a, AtBound f w (L a)) (w : Point k D) :
    ∃ a b, L a ≠ 0 ∧ Transcendental k (L b / L a) ∧ finrank k⟮L b / L a⟯ D = m := by
  obtain ⟨a,ha⟩ := hu w
  have hn := (at_bound.mp ha).1
  obtain ⟨S,hs,_⟩ := zeros_degree h hd hn (hl a)
  obtain ⟨b,hb⟩ := avoid_set hl hu S
  refine ⟨a,b,hn,pair_degree h hd hp (hl a) (hl b) hn fun v hv => hb v (hs v ?_)⟩
  have hh := (mem_series hn).mp (hl a) v
  rw [at_bound] at hv
  have ht : placeOrder v.val (L a) + f v.val ≠ 0 := fun he => hv ⟨hn,he⟩
  unfold zeros
  omega

end Septic.CurveIndex
