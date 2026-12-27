import Septic.DoubleShift
import Septic.ExternalArguments

/-! Записка 43, лемма 3. Сдвиги сохраняют последовательную
трансцендентность. Получаем четырнадцать независимых классов
с обоими параметрами в E. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {F k E M : Type} [Field F] [Field k] [Field E] [Field M]
    [Algebra F M] [Algebra k M] {p q : M}

theorem trans_shift (hp : Transcendental F p) (a : F) :
    Transcendental F (p + algebraMap F M a) := by
  intro h
  have hh := (algebraicClosure F M).sub_mem (mem_algebraicClosure_iff.mpr h)
    ((algebraicClosure F M).algebraMap_mem a)
  rw [add_sub_cancel_right] at hh
  exact hp (mem_algebraicClosure_iff.mp hh)

theorem shift_adjoin (p : M) (a : F) : F⟮p + algebraMap F M a⟯ = F⟮p⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (F⟮p⟯.add_mem (mem_adjoin_simple_self F p)
      (F⟮p⟯.algebraMap_mem a))
  · let Q := F⟮p + algebraMap F M a⟯
    have hh := Q.sub_mem (mem_adjoin_simple_self F _) (Q.algebraMap_mem a)
    rw [add_sub_cancel_right] at hh
    exact adjoin_simple_le_iff.mpr hh

variable [CharZero k] [CharZero M] {t : Label → M} {D : IntermediateField k M}
    (hfg : (⊤ : IntermediateField k M).FG) (ht : ∀ i, t i ∈ D)
    (r : Realizes k t) (hi : Function.Injective t)

include hfg ht r hi in
theorem fourteen_shifts (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q) :
    ∃ a b : k, Transcendental D (p + algebraMap k M a) ∧
      Transcendental D⟮p + algebraMap k M a⟯ (q + algebraMap k M b) ∧
      IndependentSquares (Sum.elim (fun i => t i - (p + algebraMap k M a))
        (fun i => t i - (q + algebraMap k M b))) := by
  have hq' : Transcendental D q := fun h => hq (h.tower_top D⟮p⟯)
  letI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨a,ha⟩ := (double_shift hfg ht r hi hp hq').exists
  obtain ⟨b,hb⟩ := ha.exists
  refine ⟨a,b,trans_shift hp (algebraMap k D a),?_,hb⟩
  have he : D⟮p + algebraMap k M a⟯ = D⟮p⟯ := shift_adjoin p (algebraMap k D a)
  rw [he]
  exact trans_shift hq (algebraMap D D⟮p⟯ (algebraMap k D b))

include hfg ht r hi in
theorem fourteen_classes (E : Type) [Field E] [Algebra k E] [Algebra E M]
    [IsScalarTower k E M] [CharZero E] [Algebra.IsAlgebraic E M]
    (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3) :
    ∃ p q : E, Transcendental D (algebraMap E M p) ∧
      Transcendental D⟮algebraMap E M p⟯ (algebraMap E M q) ∧
      IndependentSquares (Sum.elim (fun i => t i - algebraMap E M p)
        (fun i => t i - algebraMap E M q)) := by
  obtain ⟨p,q,hp,hq⟩ := external_arguments E hd hm
  obtain ⟨a,b,h₁,h₂,h₃⟩ := fourteen_shifts hfg ht r hi hp hq
  refine ⟨p + algebraMap k E a,q + algebraMap k E b,?_⟩
  let H (u v : M) := Transcendental D u ∧ Transcendental D⟮u⟯ v ∧
    IndependentSquares (Sum.elim (fun i => t i - u) (fun i => t i - v))
  change H (algebraMap E M (p + algebraMap k E a)) (algebraMap E M (q + algebraMap k E b))
  simp only [map_add,← IsScalarTower.algebraMap_apply k E M]
  exact ⟨h₁,h₂,h₃⟩

end Septic
