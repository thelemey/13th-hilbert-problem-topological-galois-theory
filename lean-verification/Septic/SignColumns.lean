import Septic.LogField
import Septic.SevenTrace
import Septic.SepticWedge

/-! Записка 48, §4. Четыре входных столбца и вычисление
производной корня по исходному уравнению. -/
namespace Septic
open Module
variable {k E A : Type} [Field k] [Field E] [Field A] [Algebra k E] [Algebra E A]
    [Algebra k A] [IsScalarTower k E A] [CharZero E] [Algebra.IsAlgebraic E A]
    {d : Fin 3 → Derivation k E E}

noncomputable def signColumns (d : Fin 3 → Derivation k E E) (z : A) :=
  Fintype.linearCombination E (Fin.cons (α := fun _ : Fin 4 => A) 1
    (fun i : Fin 3 => prolong A (d i) z / z))

theorem signColumns_range {u : Fin 3 → E} (hu : IsTranscendenceBasis k u)
    (hd : ∀ i j, d j (u i) = if i = j then 1 else 0) (z : A) :
    LinearMap.range (signColumns d z) = elementW k E z := by
  let w := fun i : Fin 3 => prolong A (d i) z / z
  have he : Set.range (Fin.cons (α := fun _ : Fin 4 => A) 1 w) =
      insert 1 (Set.range w) := by
    ext a
    simp [Set.mem_range,Fin.exists_fin_succ,eq_comm]
  rw [signColumns,Fintype.range_linearCombination,he,Submodule.span_insert,sup_comm,
    coordinate_W hu hd]

theorem sign_root_derivative {a b c : E} {x : A}
    (hd : ∀ i j, d j (![a,b,c] i) = if i = j then 1 else 0)
    (hf : f (algebraMap E A a) (algebraMap E A b) (algebraMap E A c) x = 0)
    (δ : Derivation k E E) :
    let j := algebraMap E A
    fx (j a) (j b) (j c) x ≠ 0 ∧ prolong A δ x =
      -(x^3 * j (δ a) + x^2 * j (δ b) + x * j (δ c)) / fx (j a) (j b) (j c) x := by
  have hc : d 2 a = 0 ∧ d 2 b = 0 ∧ d 2 c = 1 := by
    simpa using And.intro (hd 0 2) (And.intro (hd 1 2) (hd 2 2))
  have hs := simple_of_direction (prolong A (d 2)) (a := algebraMap E A a)
    (b := algebraMap E A b) (c := algebraMap E A c) (by
    rw [prolong_spec _ a,prolong_spec _ b,prolong_spec _ c,hc.1,hc.2.1,hc.2.2,map_one,map_zero]
    exact ⟨rfl,rfl,rfl⟩) hf
  refine ⟨hs,?_⟩
  rw [implicit_derivative _ hf hs,prolong_spec δ a,prolong_spec δ b,prolong_spec δ c]

end Septic
