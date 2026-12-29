import Septic.FreeParameter
import Septic.RationalParameter

/-! Записка 52. Замена двух независимых координат и вложение поля параметра. -/
namespace Septic.Ninety
open IntermediateField
open scoped IntermediateField
variable {B P : Type} [Field B] [Field P] [Algebra B P]

theorem change_pair {t b : P} (hi : AlgebraicIndependent B ![b,t]) (q : B) :
    let y := b - t * algebraMap B P q
    Transcendental B y ∧ Transcendental B⟮y⟯ t := by
  intro y
  obtain ⟨ht,hb⟩ := independent_pair_iff.mp hi
  have hh : Transcendental B⟮t⟯ y := by
    intro hy
    have hu := hy.add (algebraic_mem_of (B⟮t⟯.mul_mem (mem_adjoin_simple_self B t)
      (B⟮t⟯.algebraMap_mem q)))
    unfold y at hu
    rw [sub_add_cancel] at hu
    exact hb hu
  exact ⟨fun h => hh (h.tower_top _),exchange_transcendental ht hh⟩

theorem over_image {A : Type} [Field A] [Algebra B A] {r : A} {t : P}
    (gen : B⟮r⟯ = ⊤) (e : A →ₐ[B] P) (ht : Transcendental B⟮e r⟯ t) :
    letI : Algebra A P := e.toAlgebra
    Transcendental A t := by
  letI : Algebra A P := e.toAlgebra
  apply transcendental_over ht
  intro a
  have ha : a ∈ B⟮r⟯ := by rw [gen]; trivial
  change IsAlgebraic B⟮e r⟯ (e a)
  have he : e a ∈ B⟮r⟯.map e := ⟨a,ha,rfl⟩
  rw [adjoin_map,Set.image_singleton] at he
  exact algebraic_mem_of he

theorem parameter_pair {A : Type} [Field A] [Algebra B A] {r : A} {t b : P}
    (hr : Transcendental B r) (gen : B⟮r⟯ = ⊤) (hi : AlgebraicIndependent B ![b,t]) (q : B) :
    ∃ e : A →ₐ[B] P, e r + t * algebraMap B P q = b ∧
      letI : Algebra A P := e.toAlgebra
      Transcendental A t := by
  obtain ⟨hy,ht⟩ := change_pair hi q
  obtain ⟨e,he⟩ := rational_parameter hr gen hy
  exact ⟨e,by rw [he,sub_add_cancel],over_image gen e (by rw [he]; exact ht)⟩

end Septic.Ninety
