import Septic.CurveSupport
import Septic.FiberGenus

/-! Записка 45. Одновременный выбор всех мест, нужных для
формул (2)–(5). Полнота над диагональю следует из носителей
делителей p, q и p−q. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {y t : Label → M} {p q s : M} {g : ℕ} {S : Finset (Valuation M ℤᵐ⁰)}

structure FiberPlaces (D : IntermediateField k M) (S : Finset (Valuation M ℤᵐ⁰))
    (y t : Label → M) (p q s : M) : Prop where
  valid : ∀ v ∈ S, CurvePlace D v
  left : Supported D S p
  right : Supported D S q
  cover : CoversDiagonal D S id p q
  sums : FiberSums S id y t p q s

theorem covers_diagonal (hs : ∀ v ∈ S, CurvePlace D v) (hp : Supported D S p)
    (hq : Supported D S q) (hd : Supported D S (p-q)) : CoversDiagonal D S id p q := by
  refine ⟨fun v hv => (hs v hv).1,fun v hv he ho => ⟨v,?_,rfl⟩⟩
  have hh : CurvePlace D v := ⟨hv,fun a => he _ a.property⟩
  by_contra hn
  have ha := not_ne_iff.mp (mt (hp v hh) hn)
  have hb := not_ne_iff.mp (mt (hq v hh) hn)
  have hc := not_ne_iff.mp (mt (hd v hh) hn)
  simp [diagonalOrder,poleOrder,ha,hb,hc] at ho

theorem fiber_places [IsAlgClosed D] [CharZero M] (h : CurveField D M)
    (y t : Label → M) (p q s : M) :
    ∃ S, FiberPlaces D S y t p q s := by
  classical
  let B : Finset M := {p,q,s,p-q} ∪ univ.image (fun i => t i-p) ∪
    univ.image (fun i => t i-q) ∪ univ.image (tripleSection t (fiberVector y t q))
  obtain ⟨S,hs,hb⟩ := h.support B
  have hp := hb p (by simp [B])
  have hq := hb q (by simp [B])
  have hd := hb (p-q) (by simp [B])
  refine ⟨S,hs,hp,hq,covers_diagonal hs hp hq hd,h.sum hs (hb s (by simp [B])),
    h.sum hs hd,fun i => h.sum hs (hb _ ?_),fun i => h.sum hs (hb _ ?_),
    fun T => h.sum hs (hb _ ?_)⟩
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ i))))
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ T))

end Septic
