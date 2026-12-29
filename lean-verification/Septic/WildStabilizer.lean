import Septic.HasseResidueRoots
import Septic.WildReduction
import Septic.SpecialLabels

/-! Записка 56. §5. Стабилизатор места тривиален, если вычеты всех семи корней лежат в вычетах базы. -/
namespace Septic.Wild
open IsLocalRing HasseWitt
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {V : ValuationSubring M} {x : Label → M} {a b c : M} {u v w : Resid V}

def Preserves (V : ValuationSubring M) (σ : M ≃ₐ[E] M) : Prop :=
  ∀ z, σ z ∈ V ↔ z ∈ V

theorem Preserves.zero {σ : M ≃ₐ[E] M} (h : Preserves V σ)
    (ha : Reduces V a 0) : Reduces V (σ a) 0 := by
  obtain ⟨A,rfl,hA⟩ := ha
  let B : V := ⟨σ (V.subtype A),(h _).mpr A.property⟩
  refine ⟨B,rfl,?_⟩
  by_contra hn
  have hb : Reduces V (σ (V.subtype A)) (IsLocalRing.residue V B) := ⟨B,rfl,rfl⟩
  obtain ⟨D,hD,_⟩ := hb.inv hn
  have hi : (V.subtype A)⁻¹ ∈ V := (h _).mp (by rw [map_inv₀,← hD];exact D.property)
  have he : V.subtype A ≠ 0 := by
    intro hz
    exact hb.ne_zero hn (by rw [hz,map_zero])
  have hd : IsUnit A := isUnit_iff_exists_inv.mpr
    ⟨⟨_,hi⟩,Subtype.ext (mul_inv_cancel₀ he)⟩
  exact (residue_ne_zero_iff_isUnit A).mpr hd hA

theorem Preserves.same {σ : M ≃ₐ[E] M} (h : Preserves V σ)
    (ha : Reduces V a u) (hb : Reduces V (σ a) v)
    {d : E} (hd : Reduces V (algebraMap E M d) u) : v = u := by
  have ht := ha.sub hd
  rw [sub_self] at ht
  have he := h.zero ht
  rw [map_sub,σ.commutes] at he
  exact sub_eq_zero.mp ((hb.sub hd).unique he)

theorem trivial_stabilizer (hx : RootLabels a b c x)
    (ha : Reduces V a u) (hb : Reduces V b v) (hc : Reduces V c w)
    (hs : (septic u v w).Separable)
    (hr : ∀ z, f u v w z = 0 → ∃ d : E, Reduces V (algebraMap E M d) z)
    {g : A7} {σ : M ≃ₐ[E] M} (hg : ∀ i, σ (x i) = x (g • i))
    (h : Preserves V σ) : g = 1 := by
  obtain ⟨z,hz,hroot⟩ := reduce_root_labels hx ha hb hc hs
  apply Subtype.ext
  apply Equiv.ext
  intro i
  obtain ⟨d,hd⟩ := hr _ (hroot.roots i)
  apply hroot.inj
  exact h.same (hz i) (by rw [hg];exact hz (g • i)) hd

end Septic.Wild
