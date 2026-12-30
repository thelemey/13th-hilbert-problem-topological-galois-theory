import Septic.CurveIndexHookSigns
import Septic.PriceJMSymmetric

/-! Записка 04. §6. Дихотомия для представления симметрической группы. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}

open Equiv.Perm
variable [CharZero k] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem initial_line (h : Chain s 7) (hr : Realized s) (hp : Occurs s 7 p)
    (ha : initial p) : ∃ v, v ≠ 0 ∧ ((∀ i < 5, s i v = v) ∨ ∀ i < 5, s i v = -v) := by
  obtain ⟨v,hv,he⟩ := hp.2
  have hi := initial_values ha
  have hf (i : ℕ) (hit : i < 5) : s i v =
      ((atZ p (i+1) : k) - (atZ p i : k)) • v := by
    apply he.fixed h (by omega)
    intro ht
    obtain ⟨t,h₁,h₂,hu⟩ := ht.integral h hr (show i < 7 by omega)
    have hh : atZ p (i+1) = t := Int.cast_injective (α:=k) (by
      simpa only [exchange,↓reduceIte] using hu)
    rcases hi with hi|hi <;> rw [hi _ (by omega)] at hh <;> omega
  refine ⟨v,hv,?_⟩
  rcases hi with hi|hi
  · left
    intro i hit
    rw [hf i hit,hi _ (by omega),hi _ (by omega),
      show ((↑(i+1:ℕ) : ℤ) : k) - (↑i : ℤ) = 1 by push_cast;ring,one_smul]
  right
  intro i hit
  rw [hf i hit,hi _ (by omega),hi _ (by omega),
    Int.cast_neg,Int.cast_neg,show ((-(↑(i+1:ℕ) : ℤ)) : k) - (-(↑i : ℤ)) = -1 by push_cast;ring,neg_one_smul]

theorem dichotomy [IsAlgClosed k] [Nontrivial V]
    (ρ : Perm (Fin 7) →* Module.End k V)
    (hd : finrank k V < 28) (hf : Reflects (fun i => ρ (adj i)) 7) :
    (∃ v, v ≠ 0 ∧ ∀ g, ρ (JM.stabilizer g) v = v ∨ ρ (JM.stabilizer g) v = -v) ∨
    (∃ v, v ≠ 0 ∧ (∀ i < 3, ρ (adj i) v = v) ∧ (∀ i, 4 ≤ i → i < 6 → ρ (adj i) v = -v)) := by
  have hr : Realized (fun i => ρ (adj i)) :=
    ⟨Perm (Fin 7),inferInstance,inferInstance,ρ,fun i => ⟨adj i,rfl⟩⟩
  rcases hook_or_initial (adj_chain ρ) hr hd hf with ⟨p,hp,ha⟩|hh
  case inr => exact Or.inr (hook_block (adj_chain ρ) hr hh)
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

end Septic.CurveIndex
