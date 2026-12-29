import Septic.FixedTransfer
import Septic.RightChoice
import Septic.FieldDegrees

/-! Записка 51. Проективные коэффициенты B и параметр d. Устранение общего множителя при квадрате правой семёрки. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}
open Descent Quarter
variable {B : Frame M}

noncomputable def parameterField (k : Type) [Field k] [Algebra k M] (B : Frame M) (d : M) :=
  enlarge (coordinates (⊥ : IntermediateField k M) (entries B)) d

theorem entry_nonzero (B : Frame M) : ∃ i, entries B i ≠ 0 := by
  by_contra! h
  have ha : B.a = 0 := h 0
  have hb : B.b = 0 := h 1
  exact B.det (by simp [ha,hb])

theorem parameter_arrow (k : Type) [Field k] [Algebra k M]
    (he : GraphEq x y B.a B.b B.c B.e) (d : M) :
    Nonempty (Arrow (parameterField k B d) x y) := by
  obtain ⟨i,hi⟩ := entry_nonzero B
  let z := entries B i
  have hz : z ≠ 0 := hi
  have hh (j) : entries B j/z ∈ parameterField k B d :=
    le_enlarge _ _ (Descent.ratio_mem (⊥ : IntermediateField k M) (entries B) j i)
  refine ⟨B.a/z,B.b/z,B.c/z,B.e/z,hh 0,hh 1,hh 2,hh 3,?_,fun j => ?_⟩
  · convert div_ne_zero B.det (pow_ne_zero 2 hz) using 1
    ring
  simp only [div_eq_mul_inv]
  linear_combination z⁻¹*he j

theorem normalize_square [IsAlgClosed M] (he : GraphEq x y B.a B.b B.c B.e)
    (h : RightChoice k (squared y) t d r) (hy : Function.Injective (squared y)) :
    ∃ T, ProjectivePair t T ∧ Nonempty (SquareData (parameterField k B d) x y T) := by
  obtain ⟨A⟩ := parameter_arrow k he d (B:=B)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq r⁻¹ (by decide : 0 < 2)
  have hn : z ≠ 0 := fun hh => inv_ne_zero h.scale (by rw [← hz,hh];norm_num)
  let T (i) := z*t i
  have hp : ProjectivePair t T := ⟨z,0,0,1,by simpa using hn,by intro i;simp [T]⟩
  let P := parameterField k B d
  have hd : d ∈ P := mem_enlarge _ _
  have g : GraphEq (squared y) (squared T) (-1) 1 (-d) 1 := by
    intro i
    have hu : squared T i = r⁻¹*squared t i := by simp only [squared,T,mul_pow,hz]
    rw [hu,show -d*squared y i+1 = 1-d*squared y i by ring,mul_left_comm,h.values,
      inv_mul_cancel_left₀ h.scale]
    ring
  let C : Arrow P (squared y) (squared T) :=
    ⟨-1,1,-d,1,P.neg_mem P.one_mem,P.one_mem,P.neg_mem hd,P.one_mem,
      by convert sub_ne_zero.mpr h.regular using 1;ring,g⟩
  exact ⟨T,hp,⟨A,C,C.pair.injective hy⟩⟩

end Septic.Parameters
