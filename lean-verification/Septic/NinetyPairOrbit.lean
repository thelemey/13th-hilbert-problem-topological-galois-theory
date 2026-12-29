import Septic.NinetyMarked
import Septic.NinetyJordan

/-! Записка 52. Стабилизатор неупорядоченной пары и делимость порядка группы на пять. -/
namespace Septic.Ninety
open Finset Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)} {d a b i j r : Label}

def keepPair (H : Subgroup (Perm Label)) (a b : Label) : Subgroup (Perm Label) where
  carrier := {g | g ∈ H ∧ Matches (g a) (g b) a b}
  one_mem' := ⟨H.one_mem,.inl ⟨rfl,rfl⟩⟩
  mul_mem' := by
    rintro g h ⟨hg,hu⟩ ⟨hh,hv⟩
    refine ⟨H.mul_mem hg hh,?_⟩
    rcases hv with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
      simp only [Perm.mul_apply,ha,hb,Matches] at * <;> tauto
  inv_mem' := by
    rintro g ⟨hg,hu⟩
    refine ⟨H.inv_mem hg,?_⟩
    rcases hu with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact .inl ⟨g.symm_apply_eq.mpr ha.symm,g.symm_apply_eq.mpr hb.symm⟩
    exact .inr ⟨g.symm_apply_eq.mpr hb.symm,g.symm_apply_eq.mpr ha.symm⟩

theorem pair_orbit (hab : a ≠ b) (ha : d ≠ a) (hb : d ≠ b)
    (ht : ∀ i, i ≠ a → i ≠ b → (a,b) ∈ marked H d a b i) : 5 ∣ Nat.card H := by
  let K := keepPair H a b
  have hs : orbit K d = ↑({a,b}ᶜ : Finset Label) := by
    ext i
    simp only [Finset.mem_coe,mem_compl,mem_insert,mem_singleton,not_or]
    constructor
    · rintro ⟨g,rfl⟩
      have hh : (a,b) ∈ marked H d a b (g • d) :=
        marked_iff.mpr ⟨g,g.property.1,rfl,g.property.2⟩
      exact ⟨(marked_distinct hab ha hb hh).1,(marked_distinct hab ha hb hh).2.1⟩
    rintro ⟨hi,hj⟩
    obtain ⟨g,hg,he,hu⟩ := marked_iff.mp (ht i hi hj)
    exact ⟨⟨g,hg,hu⟩,he⟩
  have he := (stabilizer K d).index_dvd_card
  rw [index_stabilizer,hs,Set.ncard_coe_finset,Finset.card_compl] at he
  have hl : K ≤ H := fun _ h => h.1
  apply dvd_trans _ (Subgroup.card_dvd_of_le hl)
  simpa [Label,hab] using he

end Septic.Ninety
