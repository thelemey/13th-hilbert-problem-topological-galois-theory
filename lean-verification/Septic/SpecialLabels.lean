import Septic.SpecialRoot
import Septic.RootLabels
import Septic.DiagramThree

/-! Записка 47. Согласование нумерации семи корней с заданными
вычетами. Коэффициенты поднимаются одновременно и независимо. -/
namespace Septic.Diagram
open IsLocalRing Polynomial
variable {M : Type} [Field M] {V : ValuationSubring M}
    {a b c : M} {x : Label → M}

variable [IsAlgClosed M]

theorem lift_septic_root (A B C' : V) {z : Resid V}
    (h : f (residue V A) (residue V B) (residue V C') z = 0) :
    ∃ u : V, f (V.subtype A) (V.subtype B) (V.subtype C') (V.subtype u) = 0 ∧
      residue V u = z := by
  let P : Polynomial V := X^7 + C A * X^3 + C B * X^2 + C C' * X + 1
  have hm : P.Monic := by
    simp only [P,add_assoc]
    apply monic_X_pow_add
    compute_degree!
  have hh : (P.map (residue V)).eval z = 0 := by
    simpa [P,f] using h
  obtain ⟨u,hu,he⟩ := lift_residue_root hm hh
  exact ⟨u,by simpa [P,f] using congrArg V.subtype hu,he⟩

theorem lift_labels {k : Type} [Field k] (j : k →+* Resid V)
    {A B C : k} {r : Label → k} (hr : Function.Injective r) (hz : ∀ i, f A B C (r i) = 0)
    (hx : RootLabels a b c x) (ha : Reduces V a (j A)) (hb : Reduces V b (j B))
    (hc : Reduces V c (j C)) :
    ∃ e : Equiv.Perm Label, ∀ i, Reduces V (x (e i)) (j (r i)) := by
  obtain ⟨a,rfl,ha⟩ := ha
  obtain ⟨b,rfl,hb⟩ := hb
  obtain ⟨c,rfl,hc⟩ := hc
  have hu (i : Label) : ∃ l, Reduces V (x l) (j (r i)) := by
    have hh : f (residue V a) (residue V b) (residue V c) (j (r i)) = 0 := by
      rw [ha,hb,hc]
      simpa [f] using congrArg j (hz i)
    obtain ⟨u,hu,he⟩ := lift_septic_root a b c hh
    obtain ⟨l,hl⟩ := hx.all _ hu
    exact ⟨l,u,hl.symm,he⟩
  choose e he using hu
  have hi : Function.Injective e := by
    intro m n hm
    exact hr (j.injective ((he m).unique (hm.symm ▸ he n)))
  exact ⟨Equiv.ofBijective e (⟨hi,Finite.surjective_of_injective hi⟩),he⟩

end Septic.Diagram
