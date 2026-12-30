import Septic.PriceJMRelation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 58. §8. Стандартная гиперплоскость и линейное отображение из неё. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable {ρ : G →* Module.End k V} {p : G →* S} {χ : G →* k} {u : Letter → V}

def Irred (ρ : G →* Module.End k V) : Prop :=
  ∀ W : Submodule k V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

noncomputable def total (k : Type) [Field k] : (Letter → k) →ₗ[k] k where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [mul_sum]

noncomputable def aug (k : Type) [Field k] : Submodule k (Letter → k) :=
  LinearMap.ker (total k)

def spike (i : Letter) (c : k) : Letter → k := fun j => if i = j then c else 0

theorem total_spike (i : Letter) (c : k) : total k (spike i c) = c := by
  change ∑ j, (if i = j then c else 0) = c
  simp

theorem aug_rank (k : Type) [Field k] : finrank k (aug k) = 6 := by
  have he : Function.Surjective (total k) := fun c => ⟨_,total_spike 0 c⟩
  have hh := (total k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he,finrank_top,finrank_self,
    finrank_fintype_fun_eq_card,show Fintype.card Letter = 7 from rfl] at hh
  unfold aug
  omega

noncomputable def synthesis (u : Letter → V) : (Letter → k) →ₗ[k] V where
  toFun x := ∑ i, x i • u i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [mul_smul,smul_sum]

theorem synthesis_spike (i : Letter) (u : Letter → V) :
    synthesis u (spike i (1:k)) = u i := by
  change ∑ j, (if i = j then (1:k) else 0) • u j = u i
  simp [ite_smul]

theorem Columns.compatible (hu : Columns ρ p χ u) (g : G) (x : Letter → k) :
    ρ g (synthesis u x) = χ g • synthesis u (fun i => x ((p g)⁻¹ i)) := by
  change ρ g (∑ i, x i • u i) = χ g • ∑ i, x ((p g)⁻¹ i) • u i
  rw [← Equiv.sum_comp (p g) (fun i => x ((p g)⁻¹ i) • u i)]
  simp only [map_sum,map_smul,hu _ _,smul_sum,inv_apply_self]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem aug_moved (p : S) (x : Letter → k) (hx : x ∈ aug k) :
    (fun i => x (p⁻¹ i)) ∈ aug k := by
  change ∑ i, x (p⁻¹ i) = 0
  exact (Equiv.sum_comp p⁻¹ x).trans hx

theorem Columns.independent [CharZero k] (hu : Columns ρ p χ u)
    (hp : EvenAction p χ) (hn : ∃ i j, u i ≠ u j) :
    Function.Injective ((synthesis u).domRestrict (aug k)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,hx⟩ he
  change ∑ i, x i • u i = 0 at he
  have hc : x = fun _ => x 0 := funext fun i => hu.constant hp he hn i 0
  change ∑ i, x i = 0 at hx
  rw [hc,sum_const,card_univ,show Fintype.card Letter = 7 from rfl,nsmul_eq_mul] at hx
  have hz := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  apply Subtype.ext
  change x = 0
  rw [hc,hz]
  rfl

end JM

end Septic.Price
