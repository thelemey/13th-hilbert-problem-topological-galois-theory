import Septic.PricePlaneUpper
import Septic.PricePlaneQuadratic
import Septic.PricePlaneRepresent

/-! Записка 58. §§3–4. Передача столбцов в уравнение и инвариантность на образующих. -/
namespace Septic.Price
open Module
open scoped Classical
namespace Plane
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    {t c : k} {r : ℕ} {R : G →* Module.End k (Space k)}

theorem column (A : Raw) (t : k) (i j : Fin 3) :
    lin t A (e k j) i = read t (A i j)/2 := by
  rw [lin,Matrix.toLin'_apply,e,Matrix.mulVec_single_one]
  rfl

theorem at_column (A : Raw) (t : k) (u : Space k →ₗ[k] M) (j : Fin 3) :
    u (lin t A (e k j)) =
      (read (algebraMap k M t) (A 0 j)/2) * u (e k 0) +
      (read (algebraMap k M t) (A 1 j)/2) * u (e k 1) +
      (read (algebraMap k M t) (A 2 j)/2) * u (e k 2) := by
  conv_lhs => rw [coordinates (lin t A (e k j))]
  simp only [map_add,map_smul,column]
  simp only [map_add,Algebra.smul_def,map_div₀,map_ofNat,read,map_intCast,map_mul]

def rotation : Raw :=
  ![![(0,0),(0,0),(2,0)],![(2,0),(0,0),(0,0)],![(0,0),(2,0),(0,0)]]
def halfTurn : Raw :=
  ![![(2,0),(0,0),(0,0)],![(0,0),(-2,0),(0,0)],![(0,0),(0,0),(-2,0)]]

theorem frame_of_columns [CharZero k] {g h : G} (hg : R g = lin t rotation)
    (hh : R h = lin t halfTurn) : Frame R := by
  refine ⟨⟨g,?_,?_⟩,⟨h,?_,?_⟩⟩ <;> first | rw [hg] | rw [hh]
  all_goals
    funext j
    rw [column]
    fin_cases j <;> norm_num [rotation,halfTurn,e,Pi.single_apply,read,Fin.ext_iff]

def Preserves (M : Type) [Field M] [Algebra k M] (r : ℕ) (c : k)
    (A : Module.End k (Space k)) : Prop :=
  ∀ u : Space k →ₗ[k] M, value r c (u.comp A) = value r c u

theorem from_generators {A : Fin 3 → Module.End k (Space k)}
    (hi : ∀ P : Module.End k (Space k) → Prop, P 1 →
      (∀ j a, P a → P (A j * a)) → ∀ u, P (R u))
    (hf : ∀ j, Preserves M r c (A j)) : Invariant M R r c := by
  apply hi (Preserves M r c)
  · intro u;rfl
  intro j a ha u
  exact (ha (u.comp (A j))).trans (hf j u)

end Plane

end Septic.Price
