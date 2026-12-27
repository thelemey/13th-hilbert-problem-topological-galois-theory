import Septic.PencilBracket
import Septic.RankParameters

/-! Записка 44, §4. Скачок ранга на два вынуждает общий пучок,
включая отсутствие исключительных случаев на границе выбранной карты. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {x t : Label → M} {A B C l p q : M}

theorem parameter_mem (D : IntermediateField k M) (p q : M) {a : M} (ha : a ∈ D) :
    a ∈ D⟮p⟯⟮q⟯ :=
  D⟮p⟯⟮q⟯.algebraMap_mem (⟨a,D⟮p⟯.algebraMap_mem (⟨a,ha⟩ : D)⟩ : D⟮p⟯)

theorem first_parameter_mem (D : IntermediateField k M) (p q : M) : p ∈ D⟮p⟯⟮q⟯ :=
  D⟮p⟯⟮q⟯.algebraMap_mem (⟨p,mem_adjoin_simple_self D p⟩ : D⟮p⟯)

theorem Pencil.parameters (h : Pencil t x A B C) (ht : ∀ i, t i ∈ D)
    (hd : Algebra.trdeg k D ≤ 1) (hx : 3 ≤ crossRank k x)
    (hl : l ≠ 0) (ha : A/l ∈ D⟮p⟯⟮q⟯) (hb : B/l ∈ D⟮p⟯⟮q⟯) (hc : C/l ∈ D⟮p⟯⟮q⟯) :
    Transcendental D p ∧ Transcendental D⟮p⟯ q := by
  let T := D⟮p⟯⟮q⟯
  have hm (i : Label) : t i ∈ T := parameter_mem D p q (ht i)
  have he (i j : Label) : minorValue (A/l) (B/l) (C/l) (t i) (t j) ∈ T :=
    T.mul_mem (T.sub_mem (hm i) (hm j)) (T.add_mem (T.add_mem
      (T.mul_mem (T.mul_mem ha (hm i)) (hm j)) (T.mul_mem hb (T.add_mem (hm i) (hm j)))) hc)
  apply rank_parameters hd hx
  intro i
  have hn : normalized x i ∈ T := by
    rw [h.cross_formula hl]
    exact T.div_mem (T.mul_mem (he _ _) (he _ _)) (T.mul_mem (he _ _) (he _ _))
  exact isAlgebraic_algebraMap (⟨_,hn⟩ : T)

theorem Pencil.generic (h : Pencil t x A B C) (ht : ∀ i, t i ∈ D)
    (hd : Algebra.trdeg k D ≤ 1) (hx : 3 ≤ crossRank k x) (hi : Function.Injective x) :
    A ≠ 0 ∧ Transcendental D (B/A) ∧ Transcendental D⟮B/A⟯ (C/A) := by
  have gen (l : M) (hl : l ≠ 0) (ha : A/l ∈ D) :=
    h.parameters ht hd hx hl (parameter_mem D (B/l) (C/l) ha)
      (first_parameter_mem D _ _) (mem_adjoin_simple_self _ _)
  have hn : A ≠ 0 := by
    intro hz
    rcases (h.nonzero hi).resolve_left (not_not.mpr hz) with hb|hc
    · have hp := (gen B hb (by simp [hz])).1
      rw [div_self hb] at hp
      exact hp isAlgebraic_one
    · have hq := (gen C hc (by simp [hz])).2
      rw [div_self hc] at hq
      exact hq isAlgebraic_one
  exact ⟨hn,gen A hn (by rw [div_self hn]; exact D.one_mem)⟩

end Septic
