import Septic.CurveIndexHookJoint

/-! Записка 04. §6. Дихотомия с сохранением уравнения четвёртого оператора. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}

open Equiv.Perm
variable [CharZero k] [FiniteDimensional k V]

theorem dichotomy_vector [IsAlgClosed k] [Nontrivial V]
    (ρ : Perm (Fin 7) →* Module.End k V)
    (hd : finrank k V < 28) (hf : Reflects (fun i => ρ (adj i)) 7) :
    (∃ v, v ≠ 0 ∧ ∀ g, ρ (JM.stabilizer g) v = v ∨ ρ (JM.stabilizer g) v = -v) ∨
    (∃ v, v ≠ 0 ∧ HookVector ρ v) := by
  have hr : Realized (fun i => ρ (adj i)) :=
    ⟨Perm (Fin 7),inferInstance,inferInstance,ρ,fun i => ⟨adj i,rfl⟩⟩
  rcases hook_or_initial (adj_chain ρ) hr hd hf with ⟨p,hp,ha⟩|hh
  case inr => exact Or.inr (hook_vector hh)
  left
  obtain ⟨v,hv,he⟩ := initial_line (adj_chain ρ) hr hp ha
  let H : Submonoid (Perm (Fin 6)) := {
    carrier := {g | ρ (JM.stabilizer g) v = v ∨ ρ (JM.stabilizer g) v = -v}
    one_mem' := Or.inl (by rw [map_one,map_one,Module.End.one_apply])
    mul_mem' := by
      intro g f hg hf
      change ρ (JM.stabilizer (g*f)) v = v ∨ ρ (JM.stabilizer (g*f)) v = -v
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
    change ρ (JM.stabilizer (swap i.castSucc i.succ)) v = v ∨
      ρ (JM.stabilizer (swap i.castSucc i.succ)) v = -v
    rw [JM.stabilizer_adj]
    exact he.imp (fun hx => hx _ i.isLt) (fun hx => hx _ i.isLt)
  exact ⟨v,hv,fun g => hh (Submonoid.mem_top g)⟩

theorem alternative [IsAlgClosed k] [Nontrivial V]
    (ρ : Alt 7 →* Module.End k V) (hd : finrank k V ≤ 13) :
    (∃ (ι : Alt 6 →* Alt 7) (v : V), Function.Injective ι ∧ v ≠ 0 ∧
      ∀ g, ρ (ι g) v = v ∨ ρ (ι g) v = -v) ∨
    (∃ v, v ≠ 0 ∧ HookVector (induce ρ) v) := by
  have hr : Reflects (fun i => induce ρ (adj i)) 7 :=
    reflects_of_odd parity parity_inj (fun _ hi => induce_odd ρ (by omega))
  rcases dichotomy_vector (induce ρ) (by rw [rank_induce];omega) hr with
    ⟨x,hx,he⟩ | hh
  · obtain ⟨a,ha⟩ := nonzero_at hx
    refine Or.inl ⟨onSix a,x a,onSix_inj a,ha,fun g => ?_⟩
    have hh : induce ρ (JM.stabilizer g.val) x a = ρ (onSix a g) (x a) := by
      change ρ (onSix a g) (x (a*sign (JM.stabilizer g.val))) = _
      rw [sign_stabilizer,mul_one]
    rw [← hh]
    exact (he g.val).imp (fun h => congrFun h a) (fun h => congrFun h a)
  exact Or.inr hh

end Septic.CurveIndex
