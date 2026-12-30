import Septic.CurveIndexHurwitzTables

/-! Записка 04. §5. Вложение группы двух образующих в группу автоморфизмов плоскости Фано. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano

abbrev generatedPair (a b : Perm Label) := Subgroup.closure ({a,b} : Set (Perm Label))

theorem pair_conjugate (ha : TwoEdges a) (hb : b.cycleType = {3,3}) (h : Crosses a b) :
    ∃ p : Perm Label, ∀ g ∈ generatedPair a b, p*g*p⁻¹ ∈ H := by
  obtain ⟨p,d,hd,he,hf⟩ := hurwitz_normal ha hb h
  obtain ⟨h₁,h₂⟩ := preserves_base hd
  let q := (fanoRelabel d)⁻¹ * p
  have hh : generatedPair a b ≤ H.comap (MulAut.conj q).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl|hg)
    · change q*g*q⁻¹ ∈ H
      rw [← he] at h₁
      simpa only [q,mul_inv_rev,inv_inv,mul_assoc] using h₁
    obtain rfl : g = b := hg
    change q*g*q⁻¹ ∈ H
    rw [← hf] at h₂
    simpa only [q,mul_inv_rev,inv_inv,mul_assoc] using h₂
  exact ⟨q,fun _ hg => hh hg⟩

theorem pair_size (ha : TwoEdges a) (hb : b.cycleType = {3,3}) (h : Crosses a b) :
    Nat.card (generatedPair a b) ≤ Nat.card H := by
  obtain ⟨p,hp⟩ := pair_conjugate ha hb h
  let f : generatedPair a b → H := fun g => ⟨MulAut.conj p g.val,hp g.val g.property⟩
  apply Nat.card_le_card_of_injective f
  intro g h he
  exact Subtype.ext ((MulAut.conj p).injective (congrArg Subtype.val he))

end Septic.CurveIndex
