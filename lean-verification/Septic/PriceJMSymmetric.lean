import Septic.PriceJMAdjacent
import Septic.PriceJMEigenline

/-! Записка 58. §8. Ненулевое представление S₇ размерности до 13 содержит прямую стабилизатора буквы. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm

theorem line_on_six [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Perm (Fin 7) →* Module.End k V)
    (hd : finrank k V < 14 ∨ (finrank k V < 19 ∧ Reflects (fun i => ρ (adj i)) 7)) :
    ∃ v, v ≠ 0 ∧ ∀ g, ρ (stabilizer g) v = v ∨ ρ (stabilizer g) v = -v := by
  have hr : Realized (fun i => ρ (adj i)) :=
    ⟨Perm (Fin 7),inferInstance,inferInstance,ρ,fun i => ⟨adj i,rfl⟩⟩
  obtain ⟨v,hv,he⟩ := (adj_chain ρ).eigenline hr hd
  let H : Submonoid (Perm (Fin 6)) := {
    carrier := {g | ρ (stabilizer g) v = v ∨ ρ (stabilizer g) v = -v}
    one_mem' := Or.inl (by rw [map_one,map_one,Module.End.one_apply])
    mul_mem' := by
      intro g f hg hf
      change ρ (stabilizer (g*f)) v = v ∨ ρ (stabilizer (g*f)) v = -v
      rw [map_mul,map_mul,Module.End.mul_apply]
      rcases hf with hf|hf
      · rw [hf]
        exact hg
      rw [hf,map_neg]
      rcases hg with hg|hg
      · exact Or.inr (congrArg Neg.neg hg)
      exact Or.inl (by rw [hg,neg_neg]) }
  have hh : ⊤ ≤ H := by
    rw [← mclosure_swap_castSucc_succ 5,Submonoid.closure_le]
    rintro g ⟨i,rfl⟩
    change ρ (stabilizer (swap i.castSucc i.succ)) v = v ∨
      ρ (stabilizer (swap i.castSucc i.succ)) v = -v
    rw [stabilizer_adj]
    exact he.imp (fun hx => hx _ i.isLt) (fun hx => hx _ i.isLt)
  exact ⟨v,hv,fun g => hh (Submonoid.mem_top g)⟩

end JM

end Septic.Price
