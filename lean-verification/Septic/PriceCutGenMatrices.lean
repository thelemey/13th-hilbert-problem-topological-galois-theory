import Septic.PriceCutGenRay

/-! Записка 58. §3. Действие над полем констант и уравнения неподвижных точек. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}
    {c : G → Fin n → Fin n → k} {L E : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000

def Over (R : Rep n M G) (c : G → Fin n → Fin n → k) : Prop :=
  ∀ g x i, R g x i = ∑ j, algebraMap k M (c g i j) * x j

theorem Over.stable (h : Over R c) (g : G) (hx : ∀ i, x i ∈ L) :
    ∀ i, R g x i ∈ L := by
  intro i
  rw [h]
  exact L.sum_mem fun j _ => mul_mem (L.algebraMap_mem _) (hx j)

theorem Over.commutes (h : Over R c) (g : G) (σ : M ≃ₐ[k] M) (x : Vec n M) :
    σ ∘ R g x = R g (σ ∘ x) := by
  funext i
  rw [Function.comp_apply,h,h,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul,σ.commutes];rfl

variable {A : Type} [CommRing A] [Algebra k A] {w : Fin n → A}

def row (c : G → Fin n → Fin n → k) (g : G) (w : Fin n → A) (i : Fin n) :=
  ∑ j, algebraMap k A (c g i j) * w j

def minor (c : G → Fin n → Fin n → k) (g : G) (w : Fin n → A) (i j : Fin n) :=
  row c g w i * w j - row c g w j * w i

theorem Over.row_map (h : Over R c) (g : G) (f : A →ₐ[k] M) (w : Fin n → A) (i : Fin n) :
    f (row c g w i) = R g (f ∘ w) i := by
  simp only [row,map_sum,map_mul,f.commutes,h g,Function.comp_apply]

theorem Over.minor_zero (h : Over R c) (f : A →ₐ[k] M) (i j : Fin n)
    (ht : Ray (R g (f ∘ w)) (f ∘ w)) : f (minor c g w i j) = 0 := by
  rw [minor,map_sub,map_mul,map_mul,h.row_map,h.row_map]
  exact sub_eq_zero.mpr (ht.cross i j)

theorem Over.minor_ne (h : Over R c) (f : A →ₐ[k] M)
    (hx : f ∘ w ≠ 0) (hf : Free R (f ∘ w)) (hg : g ≠ 1) :
    ∃ i j, minor c g w i j ≠ 0 := by
  by_contra! hn
  apply hg
  apply hf
  apply of_cross (acted_ne R g hx) hx
  intro i j
  have he := congrArg f (hn i j)
  rw [minor,map_sub,map_mul,map_mul,h.row_map,h.row_map,map_zero,sub_eq_zero] at he
  exact he

end CutGen

end Septic.Price
