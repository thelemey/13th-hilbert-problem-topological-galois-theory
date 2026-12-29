import Septic.ThresholdFano

/-! Записка 53. Явная цепочка стабилизаторов. Нижняя оценка 7 · 6 · 4 для порядка группы автоморфизмов. -/
namespace Septic.Threshold
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
namespace Fano

def h0 : Fin 7 → Perm Label :=
  ![perm ![0,6,5,4,3,1,2] ![0,5,6,4,3,2,1] (by decide),
    perm ![1,6,4,5,3,0,2] ![5,0,6,4,2,3,1] (by decide),
    perm ![2,6,3,5,4,0,1] ![5,6,0,2,4,3,1] (by decide),
    perm ![3,6,2,5,1,0,4] ![5,4,2,0,6,3,1] (by decide),
    perm ![4,6,1,5,2,0,3] ![5,2,4,6,0,3,1] (by decide),
    perm ![5,6,0,4,2,1,3] ![2,5,4,6,3,0,1] (by decide),
    perm ![6,5,0,4,1,2,3] ![2,4,5,6,3,1,0] (by decide)]

def h1 : Fin 6 → Perm Label :=
  ![perm ![0,1,2,6,5,4,3] ![0,1,2,6,5,4,3] (by decide),
    perm ![0,2,1,6,5,3,4] ![0,2,1,5,6,4,3] (by decide),
    perm ![0,3,4,6,5,2,1] ![0,6,5,1,2,4,3] (by decide),
    perm ![0,4,3,6,5,1,2] ![0,5,6,2,1,4,3] (by decide),
    perm ![0,5,6,4,3,2,1] ![0,6,5,4,3,1,2] (by decide),
    perm ![0,6,5,4,3,1,2] ![0,5,6,4,3,2,1] (by decide)]

def h2 : Fin 4 → Perm Label :=
  ![perm ![0,1,2,3,4,5,6] ![0,1,2,3,4,5,6] (by decide),
    perm ![0,1,2,4,3,6,5] ![0,1,2,4,3,6,5] (by decide),
    perm ![0,1,2,5,6,3,4] ![0,1,2,5,6,3,4] (by decide),
    perm ![0,1,2,6,5,4,3] ![0,1,2,6,5,4,3] (by decide)]

set_option maxHeartbeats 1600000

theorem h0_mem : ∀ a i j, h0 a (base.val i j) = base.val (h0 a i) (h0 a j) := by decide
theorem h1_mem : ∀ a i j, h1 a (base.val i j) = base.val (h1 a i) (h1 a j) := by decide
theorem h2_mem : ∀ a i j, h2 a (base.val i j) = base.val (h2 a i) (h2 a j) := by decide

theorem size_ge : 168 ≤ Nat.card H := by
  let f : Fin 7 → H := fun a => ⟨h0 a,mem_H (h0_mem a)⟩
  let g : Fin 6 → K := fun a => ⟨⟨h1 a,mem_H (h1_mem a)⟩,
    (show ∀ a, h1 a 0 = 0 by decide) a⟩
  let l : Fin 4 → L := fun a => ⟨⟨⟨h2 a,mem_H (h2_mem a)⟩,
    (show ∀ a, h2 a 0 = 0 by decide) a⟩,(show ∀ a, h2 a 1 = 1 by decide) a⟩
  have hf : 7 * Nat.card K ≤ Nat.card H :=
    orbit_bound (0 : Label) f (fun a b => (show ∀ i j, h0 i 0 = h0 j 0 → i = j by decide) a b)
  have hg : 6 * Nat.card L ≤ Nat.card K :=
    orbit_bound (1 : Label) g (fun a b => (show ∀ i j, h1 i 1 = h1 j 1 → i = j by decide) a b)
  have hi : Function.Injective l := fun a b he =>
    (show ∀ i j, h2 i 3 = h2 j 3 → i = j by decide) a b
      (congrArg (fun z : L => z.val.val.val 3) he)
  have hl := Nat.card_le_card_of_injective l hi
  rw [Nat.card_fin] at hl
  omega

theorem perm_card : Nat.card (Perm Label) = 5040 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

theorem size : Nat.card Planes ≤ 30 := by
  have he : Nat.card Planes * Nat.card H = 5040 := by
    rw [← Nat.card_prod,← perm_card]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup (Perm Label) base)
  have hh := Nat.mul_le_mul_left (Nat.card Planes) size_ge
  omega

end Fano

end Septic.Threshold
