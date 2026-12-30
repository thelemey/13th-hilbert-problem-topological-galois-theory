import Septic.CongruencePeriodic
import Mathlib.Order.Preorder.Finite

/-! Записка 27, лемма 3. Стабилизация подгруппой, порождённой двумя
типами операторов. Действие записано как представление над ℚ. -/
namespace Septic.Congruence
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : G →* Module.End ℚ V)

theorem image_mul (g h : G) (s : Set V) :
    ρ (g*h) '' s = ρ g '' (ρ h '' s) := by
  rw [map_mul,Set.image_image]
  rfl

theorem image_one (s : Set V) : ρ 1 '' s = s := by
  rw [map_one]
  exact Set.image_id s

def stabilizes (s : Set V) : Subgroup G where
  carrier := {g | ρ g '' s = s}
  one_mem' := image_one ρ s
  mul_mem' {g h} hg hh := by
    change ρ (g*h) '' s = s
    rw [image_mul,show ρ h '' s = s from hh]
    exact hg
  inv_mem' {g} hg := by
    change ρ g⁻¹ '' s = s
    calc
      _ = ρ g⁻¹ '' (ρ g '' s) := by rw [show ρ g '' s = s from hg]
      _ = s := by rw [← image_mul,inv_mul_cancel,image_one]

def orbit (s : Set V) : Set (Set V) := Set.range fun g => ρ g '' s

theorem periodic {s : Set V} (hs : (orbit ρ s).Finite) (g : G) :
    ∃ n : ℕ, 0 < n ∧ (ρ g ^ n) '' s = s := by
  obtain ⟨i,j,hij,he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (t:=orbit ρ s) (f:=fun i : ℕ => ρ (g^i) '' s) (fun i => ⟨g^i,rfl⟩) hs
  refine ⟨j-i,Nat.sub_pos_of_lt hij,?_⟩
  have hh := congrArg (fun t : Set V => ρ (g^i)⁻¹ '' t) he
  change ρ (g^i)⁻¹ '' (ρ (g^i) '' s) = ρ (g^i)⁻¹ '' (ρ (g^j) '' s) at hh
  rw [← image_mul,← image_mul,inv_mul_cancel,image_one,
    show (g^i)⁻¹*g^j = g^(j-i) by
      apply mul_left_cancel (a := g^i)
      rw [mul_inv_cancel_left,← pow_add,Nat.add_sub_of_le hij.le],map_pow] at hh
  exact hh.symm

def subgroupStar : Subgroup G := Subgroup.closure {g | Generator (ρ g)}

theorem fixes {v : V} (hv : (Set.range fun g => ρ g v).Finite)
    {g : G} (hg : g ∈ subgroupStar ρ) : ρ g v = v := by
  have ho : (orbit ρ {v}).Finite := by
    apply (hv.image (fun w => ({w} : Set V))).subset
    rintro _ ⟨a,rfl⟩
    exact ⟨ρ a v,⟨a,rfl⟩,Set.image_singleton.symm⟩
  have hle : subgroupStar ρ ≤ stabilizes ρ {v} := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    obtain ⟨n,hn,he⟩ := periodic ρ ho a
    rw [Set.image_singleton,Set.singleton_eq_singleton_iff] at he
    change ρ a '' {v} = {v}
    rw [Set.image_singleton,fixed_vector ha hn he]
  exact Set.singleton_eq_singleton_iff.mp
    ((Set.image_singleton (f:=ρ g) (a:=v)).symm.trans (show ρ g '' {v} = {v} from hle hg))

theorem stabilizes_space (W : Submodule ℚ V) (hw : (orbit ρ W).Finite) :
    subgroupStar ρ ≤ stabilizes ρ W := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨n,hn,he⟩ := periodic ρ hw g
  exact fixed_space hg hn he

end Septic.Congruence
