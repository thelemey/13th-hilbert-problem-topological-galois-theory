import Septic.PriceJMCharacter

/-! Записка 58. §8. Семь согласованных векторов в обоих случаях. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable {ρ : G →* Module.End k V} {p : G →* S} {χ : G →* k} {u : Letter → V}

def Columns (ρ : G →* Module.End k V) (p : G →* S) (χ : G →* k)
    (u : Letter → V) : Prop :=
  ∀ g i, ρ g (u i) = χ g • u (p g i)

theorem symmetric_columns [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ρ : S →* Module.End k V)
    (hd : finrank k V < 14 ∨ (finrank k V < 19 ∧ Reflects (fun i => ρ (adj i)) 7)) :
    ∃ (χ : S →* k) (u : Letter → V),
      Twist χ ∧ u 6 ≠ 0 ∧ Columns ρ (MonoidHom.id S) χ u := by
  obtain ⟨χ,v,hχ,hv,he⟩ := character_line ρ hd
  let D (i : Letter) := swap 6 i
  let u (i : Letter) := χ (D i) • ρ (D i) v
  refine ⟨χ,u,hχ,?_,?_⟩
  · have hh : D 6 = 1 := by exact Perm.ext fun i => by simp [D]
    rw [show u 6 = χ (D 6) • ρ (D 6) v from rfl,hh,map_one,map_one,Module.End.one_apply,one_smul]
    exact hv
  intro g i
  change ρ g (u i) = χ g • u (g i)
  let t := (D (g i))⁻¹ * (g * D i)
  have ht : t 6 = 6 := by
    rw [show t = (D (g i))⁻¹ * (g * D i) from rfl,Perm.mul_apply,Perm.mul_apply]
    apply (D (g i)).injective
    simp [D]
  have hg : g * D i = D (g i) * t := (mul_inv_cancel_left _ _).symm
  have hc : χ (D i) * χ t = χ g * χ (D (g i)) := by
    rw [show t = (D (g i))⁻¹ * (g * D i) from rfl,map_mul,map_mul,
      show (D (g i))⁻¹ = D (g i) from swap_inv _ _]
    calc
      _ = χ g * χ (D (g i)) * (χ (D i) * χ (D i)) := by ring
      _ = _ := by rw [hχ.square,mul_one]
  rw [show u i = χ (D i) • ρ (D i) v from rfl,map_smul,← Module.End.mul_apply,
    ← map_mul,hg,map_mul,Module.End.mul_apply,he _ ht,map_smul,smul_smul,hc]
  exact mul_smul _ _ _

theorem alternating_columns [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ρ : A →* Module.End k V) (hd : finrank k V < 10) :
    ∃ u : Letter → V, (∃ i, u i ≠ 0) ∧ Columns ρ A.subtype 1 u := by
  have hr : Reflects (fun i => induce ρ (adj i)) 7 :=
    reflects_of_odd parity parity_inj (fun _ hi => induce_odd ρ (by omega))
  obtain ⟨χ,u,hχ,hu,he⟩ := symmetric_columns (induce ρ) (Or.inr ⟨by rw [rank_induce];omega,hr⟩)
  obtain ⟨a,ha⟩ : ∃ a : ℤˣ, u 6 a ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let d := liftSign a
  let v (i : Letter) := u (d⁻¹ i) a
  refine ⟨v,⟨d 6,by simpa [v] using ha⟩,?_⟩
  intro g i
  let t : S := d⁻¹ * g.val * d
  have hs : sign t = 1 := by
    rw [show t = d⁻¹ * g.val * d from rfl,map_mul,map_mul,mem_alternatingGroup.mp g.property,
      mul_one,map_inv,inv_mul_cancel]
  have hf : factor a t = g := by
    apply Subtype.ext
    change d * t * (liftSign (a * sign t))⁻¹ = g.val
    rw [hs,mul_one]
    change d * (d⁻¹ * g.val * d) * d⁻¹ = g.val
    rw [← mul_assoc d (d⁻¹ * g.val) d,mul_inv_cancel_left,mul_inv_cancel_right]
  have hh := he t (d⁻¹ i)
  rw [hχ.even (mem_alternatingGroup.mpr hs),one_smul] at hh
  have hw := congrFun hh a
  change ρ (factor a t) (u (d⁻¹ i) (a * sign t)) = u (t (d⁻¹ i)) a at hw
  rw [hs,mul_one,hf,show t (d⁻¹ i) = d⁻¹ (g.val i) by simp [t]] at hw
  rw [MonoidHom.one_apply,one_smul]
  exact hw

end JM

end Septic.Price
