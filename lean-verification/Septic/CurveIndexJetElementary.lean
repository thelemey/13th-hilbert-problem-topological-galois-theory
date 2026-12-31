import Septic.CurveIndexJetRatio
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! Записка 04. §7, лемма 4. Элементарные симметрические многочлены лежат в поле отношений полной системы. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]
variable [Fintype I] [DecidableEq I] [Fintype J] [Group G] [Fintype G]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {w : J} {x : J → E} {a : I → E}
    {m : ℕ}
variable {p : I → MvPolynomial J k} {q : MvPolynomial J k} {d r n : ℕ}
    {u : Fin n → I → MvPolynomial J k}
open IntermediateField
variable {D : IntermediateField k E} {t : E}

omit [Fintype J] in
theorem homogeneous_elementary [Fintype H] (k : Type) [Field k] (s : H → J) (d : ℕ) :
    (rename s (esymm H k d)).IsHomogeneous d := by
  apply IsHomogeneous.rename_isHomogeneous
  unfold esymm
  apply IsHomogeneous.sum _ _ _ fun U hU => ?_
  have hd := (mem_powersetCard.mp hU).2
  simpa only [sum_const,smul_eq_mul,mul_one,hd] using
    IsHomogeneous.prod U (X (R:=k)) (fun _ => 1) (fun i _ => isHomogeneous_X k i)

omit [Fintype J] in
theorem JetSpans.elementary [Fintype H] (hs : JetSpans π R (m+r) u)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hp : JetSystem π R m p)
    (hn : jetEval p x a ≠ 0) (ht : t ≠ 0) (hu : ∀ i, jetEval (u i) x a / t ∈ D)
    {s : H → J} (h : ∀ g, ∃ e : Equiv.Perm H, π g ∘ s = s ∘ e)
    (hd : d ≤ r) : (univ.val.map (x ∘ s)).esymm d ∈ D := by
  rw [← aeval_esymm_eq_multiset_esymm H k,← aeval_rename]
  apply hs.invariant hw hx hp hn ht hu (homogeneous_elementary k s d) _ hd
  intro g
  obtain ⟨e,he⟩ := h g
  rw [rename_rename,he,← rename_rename,rename_esymm]

end Septic.CurveIndex
