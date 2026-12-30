import Septic.PriceJMCentral

/-! Записка 58. §8. Существование совместного собственного вектора и действие транспозиции. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}

def Joint (s : ℕ → Module.End k V) (n : ℕ) (c : ℕ → k) (v : V) : Prop :=
  ∀ i < n, X s i v = c i • v

def Weight (s : ℕ → Module.End k V) (n : ℕ) (c : ℕ → k) : Prop :=
  ∃ v, v ≠ 0 ∧ Joint s n c v

theorem Chain.exists_weight [FiniteDimensional k V] [IsAlgClosed k] [Nontrivial V]
    (h : Chain s n) : ∃ c, Weight s n c := by
  suffices hh : ∀ i ≤ n, ∃ c, Weight s i c from hh n le_rfl
  intro i hi
  induction i with
  | zero =>
    obtain ⟨x,hx⟩ := exists_ne (0:V)
    exact ⟨0,x,hx,fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨c,v,hn,hv⟩ := ih (by omega)
    let W := ⨅ j : Fin i, (X s j.val).eigenspace (c j.val)
    have hW (x) : x ∈ W ↔ Joint s i c x := by
      simp only [W,Submodule.mem_iInf,mem_eigenspace_iff,Fin.forall_iff,Joint]
    have hs (x) (hx : x ∈ W) : X s i x ∈ W := by
      apply (hW _).mpr
      intro j hj
      rw [← Module.End.mul_apply,(h.mutually hj (by omega)).eq,Module.End.mul_apply,
        (hW x).mp hx j hj,map_smul]
    obtain ⟨u,x,hx,he⟩ := eigen_in (X s i) W hs ⟨v,(hW v).mpr hv,hn⟩
    refine ⟨fun j => if j = i then u else c j,x,he.2,fun j hj => ?_⟩
    change X s j x = (if j = i then u else c j) • x
    split
    · subst j;exact he.apply_eq_smul
    exact (hW x).mp hx j (by omega)

theorem Joint.sum (hv : Joint s n c v) (hi : i ≤ n) :
    C s i v = (∑ j ∈ range i, c j) • v := by
  rw [C,LinearMap.sum_apply,Finset.sum_smul]
  exact sum_congr rfl fun j hj => hv j ((mem_range.mp hj).trans_le hi)

theorem Joint.left (hv : Joint s n c v) (h : Chain s n) (hi : i+1 < n) :
    X s i (s i v) = c (i+1) • s i v - v := by
  rw [← Module.End.mul_apply,h.left hi,LinearMap.sub_apply,Module.End.mul_apply,
    hv _ hi,map_smul,Module.End.one_apply]

theorem Joint.right (hv : Joint s n c v) (h : Chain s n) (hi : i+1 < n) :
    X s (i+1) (s i v) = c i • s i v + v := by
  rw [← Module.End.mul_apply,h.right hi,LinearMap.add_apply,Module.End.mul_apply,
    hv i (by omega),map_smul,Module.End.one_apply]

theorem Joint.other (hv : Joint s n c v) (h : Chain s n) (hi : i+1 < n)
    (hj : j < n) (h₁ : j ≠ i) (h₂ : j ≠ i+1) :
    X s j (s i v) = c j • s i v := by
  have he : Commute (s i) (X s j) := by
    rcases lt_or_gt_of_ne h₁ with hl|hl
    · exact h.before hi hl
    exact h.after hj (by omega)
  rw [← Module.End.mul_apply,← he.eq,Module.End.mul_apply,hv j hj,map_smul]

end JM

end Septic.Price
