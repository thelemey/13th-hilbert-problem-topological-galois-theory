import Septic.CurveIndexFreeSum
import Septic.CurveIndexBranchOrbit
import Septic.PriceMoveZero

/-! Записка 04. §6. Целая степень с выделенной частью на множестве исключительных орбит. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {F : IntermediateField k D} {w u : Point k D}
    {m e i j : ℕ} {S T : Finset (Point k D)}
open Threshold
variable {v : Point k D}
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}
    {f : Valuation D ℤᵐ⁰ → ℤ}

theorem moved_coeff (π : G ≃* Deck F) (hπ : ∀ g y, π g y = τ g y) (hf : Preserved τ f)
    (g : Deck F) (w : Point k D) : f (g • w).val = f w.val := by
  obtain ⟨a,ha⟩ := π.surjective g.symm
  have hw : g • w = translate (τ a) w := by
    apply Subtype.ext
    apply Valuation.ext
    intro z
    exact congrArg w.val ((congrArg (fun t : Deck F => t z) ha).symm.trans (hπ a z))
  rw [hw]
  exact hf _ _

theorem outside_degree [Finite (Deck F)] (π : G ≃* Deck F)
    (hπ : ∀ g y, π g y = τ g y) (hf : Preserved τ f) (hd : Degree k f m)
    (hs : ∀ w ∈ S, ∀ g : Deck F, g • w ∈ S)
    (ho : ∀ w ∉ S, Nat.card (orbit (Deck F) w) = Nat.card (Deck F)) :
    (Nat.card (Deck F):ℤ) ∣ (m:ℤ) - ∑ w ∈ S, f w.val := by
  obtain ⟨T,ht,he⟩ := hd
  let i : T ↪ Point k D := ⟨fun a => ⟨a.val,ht.valid a.val a.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun w : Point k D => w.val) h)⟩
  let R := T.attach.map i
  have hm (w : Point k D) (hw : f w.val ≠ 0) : w ∈ R :=
    mem_map.mpr ⟨⟨w.val,ht.cover _ hw⟩,mem_attach _ _,rfl⟩
  let a (w : Point k D) := f w.val
  have ha : (∑ w ∈ R ∪ S, a w) = (m:ℤ) := by
    rw [← sum_subset (f:=a) (show R ⊆ R ∪ S from subset_union_left)
      (fun w _ hn => by_contra fun hh => hn (hm _ hh))]
    rw [show R = T.attach.map i from rfl,sum_map]
    exact (sum_attach T f).trans he
  have hu : S ⊆ R ∪ S := subset_union_right
  change (Nat.card (Deck F):ℤ) ∣ (m:ℤ) - ∑ w ∈ S, a w
  rw [← ha,← sum_sdiff hu,add_sub_cancel_right]
  refine free_sum a (moved_coeff π hπ hf) (fun w hw => ho w (mem_sdiff.mp hw).2) ?_
  intro w hw hn g
  have h₁ : a (g • w) = a w := moved_coeff π hπ hf g w
  refine mem_sdiff.mpr ⟨mem_union_left _ (hm _ (h₁.trans_ne hn)),fun hh => (mem_sdiff.mp hw).2 ?_⟩
  simpa only [inv_smul_smul] using hs _ hh g⁻¹

end Septic.CurveIndex
