import Septic.PricePlaneFanoGraph
import Septic.PriceBinaryGroup

/-! Записка 58. §§3–4. Связь таблицы со всеми обратимыми матрицами над полем из двух элементов. -/
namespace Septic.Price
namespace Plane
namespace Fano
open Binary

def vectors : Fin 7 → V :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,1],![1,0,1],![0,1,1],![1,1,0]]

def matrix : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ![!![1,0,1; 0,0,1; 0,1,1], !![1,0,1; 0,1,0; 0,0,1], !![0,1,1; 1,0,1; 0,0,1]]

set_option maxHeartbeats 1500000 in
theorem matrix_labels : ∀ j i, (matrix j).toLin' (vectors i) = vectors (labels j i) := by
  intro j i
  funext a
  exact (by decide +kernel : ∀ j i a, ((matrix j).mulVec (vectors i)) a =
    vectors (labels j i) a) j i a

theorem vector_inj : Function.Injective vectors := by
  intro i j h
  exact (by decide +kernel : ∀ i j, (∀ a, vectors i a = vectors j a) → i = j) i j (congrFun h)

theorem matrix_bij (j : Fin 3) : Function.Bijective (matrix j).toLin' := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have nz : ∀ i, vectors i ≠ 0 := by
    intro i he
    obtain ⟨a,ha⟩ := (by decide +kernel : ∀ i, ∃ a, vectors i a ≠ 0) i
    exact ha (congrFun he a)
  let f : Fin 7 → Points := fun i => ⟨vectors i,nz i⟩
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun a b he => vector_inj (congrArg (fun x : Points => x.val) he),
      by rw [Fintype.card_fin,seven]⟩
  obtain ⟨i,hi⟩ := hb.surjective ⟨v,hn⟩
  have he : vectors i = v := congrArg Subtype.val hi
  rw [← he,matrix_labels] at hv
  exact nz _ hv

noncomputable def gen (j : Fin 3) : J :=
  Binary.act.symm (LinearEquiv.ofBijective _ (matrix_bij j))

theorem enumerate : ∃ f : Fin 168 ≃ J, f 0 = 1 ∧ ∀ i j, f (table.step i j) = gen j * f i := by
  refine correct.enumerate size (fun g v => Binary.act g v) vectors vector_inj ?_ ?_ ?_
  · intro y;change Binary.act 1 y = y;rw [map_one];rfl
  · intro a b y;change Binary.act (a*b) y = Binary.act a (Binary.act b y);rw [map_mul];rfl
  intro j a
  change Binary.act (gen j) (vectors a) = _
  rw [gen,MulEquiv.apply_symm_apply]
  exact matrix_labels _ _

end Fano

end Plane

end Septic.Price
