import Septic.FrobeniusDegree

/-! Записка 54. §5. Поля семнадцатых степеней и степень расширения над образом Фробениуса. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def powers (A : IntermediateField k R) : IntermediateField k R :=
  (A.toSubfield.map (frobenius R 17)).toIntermediateField (fun c => by
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 17)
    refine ⟨algebraMap k R b,A.algebraMap_mem b,?_⟩
    rw [frobenius_def,← map_pow,hb])

theorem mem_powers : x ∈ powers A ↔ ∃ z ∈ A, z^17 = x := Iff.rfl

theorem powers_mono (h : A ≤ B) : powers A ≤ powers B := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,h hz,rfl⟩

noncomputable def raiseMap (A : IntermediateField k R) : A →+* powers A where
  toFun x := ⟨frobenius R 17 x.val,⟨x.val,x.property,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (frobenius R 17))
  map_one' := Subtype.ext (map_one (frobenius R 17))
  map_add' x y := Subtype.ext (map_add (frobenius R 17) x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (frobenius R 17) x.val y.val)

noncomputable def raiseEquiv (A : IntermediateField k R) : A ≃+* powers A :=
  RingEquiv.ofBijective (raiseMap A) ⟨(raiseMap A).injective,by
    rintro ⟨x,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩⟩

theorem powers_degree (h : A ≤ B) :
    extensionDegree (powers A) (powers B) = extensionDegree A B := by
  have hh := powers_mono h
  rw [degree_eq h,degree_eq hh]
  letI : Algebra A B := (inclusion h).toAlgebra
  letI : Algebra (powers A) (powers B) := (inclusion hh).toAlgebra
  exact (Algebra.finrank_eq_of_equiv_equiv (raiseEquiv A) (raiseEquiv B) (by ext;rfl)).symm

theorem powers_simple (k : Type) [Field k] [IsAlgClosed k] [Algebra k R] (x : R) :
    powers k⟮x⟯ = k⟮x^17⟯ := by
  refine le_antisymm ?_ (adjoin_simple_le_iff.mpr ⟨x,mem_adjoin_simple_self k x,rfl⟩)
  rintro _ ⟨z,hz,rfl⟩
  change frobenius R 17 z ∈ k⟮x^17⟯
  change z ∈ k⟮x⟯ at hz
  refine adjoin_induction k (p:=fun y _ => frobenius R 17 y ∈ k⟮x^17⟯) ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ rfl
    exact mem_adjoin_simple_self k _
  · intro c
    rw [frobenius_def,← map_pow]
    exact IntermediateField.algebraMap_mem _ _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_inv₀]
    exact inv_mem ha
  · intro a b _ _ ha hb
    rw [map_mul]
    exact mul_mem ha hb

theorem rank_seventeen (h : CurveField k R) (hx : Transcendental k x) :
    finrank (powers (⊤ : IntermediateField k R)) R = 17 := by
  letI := finite_parameter h.fg h.trdeg hx
  let T : IntermediateField k R := ⊤
  have hp := powers_degree (show k⟮x⟯ ≤ T from le_top)
  unfold T at hp
  rw [powers_simple,degree_to_top] at hp
  have hu := powers_mono (show k⟮x⟯ ≤ T from le_top)
  rw [powers_simple] at hu
  apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank k⟮x⟯ R from finrank_pos)
  unfold T at hu
  rw [← degree_to_top (powers (⊤ : IntermediateField k R)),← hp,degree_mul hu le_top,
    degree_to_top,power_tower hx,hp,mul_comm]

end Septic.Frobenius
