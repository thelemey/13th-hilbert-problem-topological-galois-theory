import Septic.PriceJMAlternating
import Septic.PriceFixedLetter

/-! Записка 58. §8. Восстановление общего характера стабилизатора буквы. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
abbrev Letter := Fin 7
abbrev S := Perm Letter
abbrev A := alternatingGroup Letter

theorem fixes_last {g : S} (h : g 6 = 6) : ∃ t, stabilizer t = g := by
  let H := MulAction.stabilizer S (6 : Letter)
  have he : stabilizer.range ≤ H := by
    rintro _ ⟨t,rfl⟩
    change stabilizer t 6 = 6
    rw [stabilizer,viaEmbeddingHom_apply,viaEmbedding_apply_of_notMem]
    rintro ⟨i,hi⟩
    exact (by decide : ∀ i, firstSix i ≠ 6) i hi
  obtain ⟨f,hf⟩ := on_six (H:=H) (a:=6) (fun u => u.property)
  have hh : stabilizer.range = H := by
    apply Subgroup.eq_of_le_of_card_ge he
    rw [← Nat.card_congr (MonoidHom.ofInjective stabilizer_inj).toEquiv]
    exact Nat.card_le_card_of_injective f hf
  exact show g ∈ stabilizer.range from hh.symm ▸ (show g ∈ H from h)

noncomputable def sgn (k : Type) [Field k] : S →* k where
  toFun g := ((sign g : ℤˣ) : ℤ)
  map_one' := by simp
  map_mul' := by intros;simp

def Twist (χ : S →* k) : Prop := χ = 1 ∨ χ = sgn k

theorem Twist.even {χ : S →* k} (h : Twist χ) {g : S} (hg : g ∈ A) : χ g = 1 := by
  rcases h with rfl|rfl
  · rfl
  change (((sign g : ℤˣ) : ℤ) : k) = 1
  rw [mem_alternatingGroup.mp hg]
  simp

theorem Twist.square {χ : S →* k} (h : Twist χ) (g : S) : χ g * χ g = 1 := by
  rw [← map_mul]
  apply h.even
  rw [mem_alternatingGroup,map_mul]
  rcases Int.units_eq_one_or (sign g) with h|h <;> simp [h]

theorem on_generators (ρ : S →* Module.End k V) (χ : S →* k) (v : V)
    (he : ∀ i < 5, ρ (adj i) v = χ (adj i) • v) (g : S) (hg : g 6 = 6) :
    ρ g v = χ g • v := by
  obtain ⟨t,rfl⟩ := fixes_last hg
  let H : Submonoid (Perm (Fin 6)) := {
    carrier := {g | ρ (stabilizer g) v = χ (stabilizer g) • v}
    one_mem' := by
      change ρ (stabilizer 1) v = χ (stabilizer 1) • v
      rw [map_one,map_one,map_one,Module.End.one_apply,one_smul]
    mul_mem' := by
      intro a b ha hb
      change ρ (stabilizer (a*b)) v = χ (stabilizer (a*b)) • v
      rw [map_mul,map_mul,map_mul,Module.End.mul_apply,
        show ρ (stabilizer b) v = χ (stabilizer b) • v from hb,map_smul,
        show ρ (stabilizer a) v = χ (stabilizer a) • v from ha,smul_smul,mul_comm] }
  have hh : ⊤ ≤ H := by
    rw [← mclosure_swap_castSucc_succ 5,Submonoid.closure_le]
    rintro _ ⟨i,rfl⟩
    change ρ (stabilizer (swap i.castSucc i.succ)) v =
      χ (stabilizer (swap i.castSucc i.succ)) • v
    rw [stabilizer_adj]
    exact he _ i.isLt
  exact hh (Submonoid.mem_top t)

theorem character_line [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ρ : S →* Module.End k V)
    (hd : finrank k V < 14 ∨ (finrank k V < 19 ∧ Reflects (fun i => ρ (adj i)) 7)) :
    ∃ (χ : S →* k) (v : V), Twist χ ∧ v ≠ 0 ∧ ∀ g : S, g 6 = 6 → ρ g v = χ g • v := by
  have hr : Realized (fun i => ρ (adj i)) :=
    ⟨S,inferInstance,inferInstance,ρ,fun i => ⟨adj i,rfl⟩⟩
  obtain ⟨v,hv,he⟩ := (adj_chain ρ).eigenline hr hd
  rcases he with he|he
  · refine ⟨1,v,Or.inl rfl,hv,on_generators _ _ _ ?_⟩
    intro i hi
    rw [he i hi,MonoidHom.one_apply,one_smul]
  refine ⟨sgn k,v,Or.inr rfl,hv,on_generators _ _ _ ?_⟩
  intro i hi
  change ρ (adj i) v = (((sign (adj i) : ℤˣ) : ℤ) : k) • v
  rw [sign_adj (by omega),he i hi]
  simp

end JM

end Septic.Price
