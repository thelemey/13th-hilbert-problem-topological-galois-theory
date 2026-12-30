import Septic.CostProduct
import Septic.TorusPairDescent

/-! Записка 60. §1. Множество допустимых степеней, достижимость минимума и оценка сверху степенью поля расщепления. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}

open scoped Nat

def degrees (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) (d : ℕ) : Set ℕ :=
  {e | 0 < e ∧ ∃ E, unorderedField k x ≤ E ∧ extensionDegree (unorderedField k x) E = e ∧
    Descends E x d}

noncomputable def minimum (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) (d : ℕ) :=
  sInf (degrees k x d)

theorem constant_trdeg (k : Type) [Field k] [Algebra k Ω] (a : Fin n → Ω)
    (h : ∀ i, a i ∈ (⊥ : IntermediateField k Ω)) :
    Algebra.trdeg k (unorderedField k a) ≤ d := by
  have he : unorderedField k a = ⊥ := eq_bot_iff.mpr
    (adjoin_le_iff.mpr (Set.range_subset_iff.mpr (points_coeff_mem h)))
  rw [he,trdeg_eq_zero]
  exact zero_le _

theorem factorial_upper [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (hi : Function.Injective x) (d : ℕ) :
    ∃ e ∈ degrees k x d, e ≤ n ! := by
  let K := unorderedField k x
  let L := generated K x
  obtain ⟨hd,hg,π,hπ⟩ := ordered_field k hi
  let H : Subgroup (L ≃ₐ[K] L) := ⊥
  let w (i : Fin n) : L := i.val
  have hw : Function.Injective w := fun i j h => Fin.ext (Nat.cast_injective h)
  have he : extensionDegree K (fixedBase H) = Nat.card (L ≃ₐ[K] L) := by
    rw [fixedBase_degree,Subgroup.index_bot]
  have hu : Function.Injective π := by
    intro g h he
    exact agree (inside_top K x) (fun i => by rw [hπ,hπ,he])
  refine ⟨_,⟨?_,fixedBase H,fixedBase_le H,he,?_⟩,?_⟩
  · exact Nat.card_pos
  · refine equivariant_descent H le_rfl (inside K x) (fun _ => rfl) hi
      (π.comp H.subtype) (fun g => hπ g.val) w hw ?_ ?_
    · intro g i
      have hh : g.val = 1 := Subgroup.mem_bot.mp g.property
      rw [MonoidHom.comp_apply,Subgroup.subtype_apply,hh,map_one]
      rfl
    apply constant_trdeg
    intro i
    change L.val.toRingHom (i.val : L) ∈ _
    rw [map_natCast]
    exact IntermediateField.natCast_mem _ _
  have hh := Nat.card_le_card_of_injective π hu
  rwa [Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin n)),Fintype.card_perm,Fintype.card_fin] at hh

theorem minimum_spec [CharZero Ω] (k : Type) [Field k] [Algebra k Ω]
    (hi : Function.Injective x) (d : ℕ) :
    IsLeast (degrees k x d) (minimum k x d) ∧ minimum k x d ≤ n ! := by
  obtain ⟨e,he,hn⟩ := factorial_upper k hi d
  exact ⟨⟨Nat.sInf_mem ⟨e,he⟩,fun _ h => Nat.sInf_le h⟩,(Nat.sInf_le he).trans hn⟩

theorem minimum_dvd [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (hi : AlgebraicIndependent k x) (d : ℕ) : divisor n d ∣ minimum k x d := by
  obtain ⟨_,E,he,hf,hd⟩ := (minimum_spec k hi.injective d).1.1
  rw [← hf]
  exact theorem_one_lower hi he hd

end Septic.Cost
