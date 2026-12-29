import Septic.WildEmbedding

/-! Записка 56. §3. Каждому элементу простого поля соответствует ровно один автоморфизм накрытия. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField
open scoped Classical IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {b : K} {z : L}
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable [CharP L 17] (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
include hz hg

theorem translations (hr : finrank K L = 17) :
    ∃ e : (L ≃ₐ[K] L) ≃ ZMod 17, ∀ u, u z = z + prime L (e u) := by
  obtain ⟨hf,ha⟩ := step_galois hz hg
  choose i hi using fun g => deck_translation hz g
  have hn : Function.Injective i := by
    intro g r he
    apply AlgEquiv.ext
    apply step_ext hg (u:=g.toRingEquiv.toRingHom) (v:=r.toRingEquiv.toRingHom)
    · exact fun a => (g.commutes a).trans (r.commutes a).symm
    change g z = r z
    rw [← hi,← hi,he]
  letI := Fintype.ofFinite (L ≃ₐ[K] L)
  have he : Function.Bijective i := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨hn,by rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hr,ZMod.card]⟩
  exact ⟨Equiv.ofBijective i he,fun g => (hi g).symm⟩

end Septic.Wild
