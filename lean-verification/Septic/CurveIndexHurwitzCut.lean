import Septic.CurveIndexHurwitzEdges

/-! Записка 04. §5. Транзитивность двух образующих требует выхода из каждой собственной части. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}

def Crosses (a b : Perm Label) : Prop :=
  ∀ S : Finset Label, S.Nonempty → S ≠ univ → (∀ i ∈ S, b i ∈ S) → ∃ i ∈ S, a i ∉ S

theorem closed_iff (S : Finset Label) (hh : ∀ i ∈ S, g i ∈ S) (i : Label) :
    g i ∈ S ↔ i ∈ S := by
  have he : S.image g = S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hh) (card_image_of_injective S g.injective).ge
  refine ⟨fun h => ?_,hh i⟩
  have hx : g i ∈ S.image g := by rwa [he]
  obtain ⟨l,hl,e⟩ := mem_image.mp hx
  exact g.injective e ▸ hl

def keeps (S : Finset Label) : Subgroup (Perm Label) where
  carrier := {g | ∀ i, g i ∈ S ↔ i ∈ S}
  one_mem' _ := Iff.rfl
  mul_mem' {p q} hp hq i := (hp (q i)).trans (hq i)
  inv_mem' {p} hp i := by
    have hh := hp (p⁻¹ i)
    rwa [apply_inv_self,iff_comm] at hh

theorem crossing (ht : IsPretransitive (Subgroup.closure ({a,b} : Set (Perm Label))) Label) :
    Crosses a b := by
  intro S hs hu hb
  by_contra! ha
  have he : Subgroup.closure ({a,b} : Set (Perm Label)) ≤ keeps S := by
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl|hg)
    · exact closed_iff S ha
    obtain rfl : g = b := hg
    exact closed_iff S hb
  obtain ⟨i,hi⟩ := hs
  apply hu
  apply eq_univ_of_forall
  intro l
  obtain ⟨g,rfl⟩ := exists_smul_eq (Subgroup.closure ({a,b} : Set (Perm Label))) i l
  exact ((he g.property) i).mpr hi

theorem Crosses.transport (h : Crosses a b) (g : Perm Label) :
    Crosses (g*a*g⁻¹) (g*b*g⁻¹) := by
  intro S hs hu hb
  let T := S.image g.symm
  have hm (l) : l ∈ T ↔ g l ∈ S := by
    simp [T,mem_image,Equiv.symm_apply_eq]
  have hn : T ≠ univ := by
    intro he
    apply hu
    apply eq_univ_of_forall
    intro r
    obtain ⟨l,rfl⟩ := g.surjective r
    exact (hm l).mp (by rw [he];exact mem_univ _)
  have ht (l) (hl : l ∈ T) : b l ∈ T := by
    have hh := hb _ ((hm _).mp hl)
    rw [hm]
    simpa using hh
  obtain ⟨l,hl,hr⟩ := h T (hs.image g.symm) hn ht
  exact ⟨g l,(hm l).mp hl,by simpa using mt (hm (a l)).mpr hr⟩

end Septic.CurveIndex
