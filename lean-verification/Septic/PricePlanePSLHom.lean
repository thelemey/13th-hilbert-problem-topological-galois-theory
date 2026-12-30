import Septic.PricePlanePSLOrder
import Septic.PricePlanePSLTable
import Septic.PricePlaneFanoAction
import Septic.PricePlaneRepresent

/-! Записка 58. §§3–4. Изоморфная копия группы порядка 168 внутри проективной группы. -/
namespace Septic.Price
open Matrix
namespace Plane
namespace Projective

def unpack (u : Quad) : Matrix (Fin 2) (Fin 2) F := !![u.1,u.2.1;u.2.2.1,u.2.2.2]

def lift (u : Quad) (hu : det2 u = 1) : S := ⟨unpack u,by rw [det_fin_two];exact hu⟩

theorem unpack_neg (a : Quad) : unpack (-a) = -unpack a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem unpack_mul (a b : Quad) : unpack (product a b) = unpack a * unpack b := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

def images (i : Fin 168) : Q := project (lift (row i) (det_rows i))
def generators (j : Fin 3) : Q := project (lift (basis j) (det_basis j))

theorem images_zero : images 0 = 1 := by
  have he : lift (row 0) (det_rows 0) = 1 := by
    apply Subtype.ext
    change unpack (row 0) = 1
    rw [show row 0 = (1,0,0,1) by decide +kernel]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [images,he,map_one]

theorem images_step (i : Fin 168) (j : Fin 3) :
    images (Fano.table.step i j) = generators j * images i := by
  rw [images,generators,images,← map_mul]
  apply same_sign
  change unpack (row (Fano.table.step i j)) = unpack (basis j) * unpack (row i) ∨
    unpack (row (Fano.table.step i j)) = -(unpack (basis j) * unpack (row i))
  rcases signs i j with h|h
  · exact Or.inl (by rw [h,unpack_mul])
  exact Or.inr (by rw [h,unpack_neg,unpack_mul])

theorem generators_nonzero : generators 0 ≠ 1 := by
  intro h
  have hc : lift (basis 0) (det_basis 0) ∈ Subgroup.center S :=
    (QuotientGroup.eq_one_iff _).mp h
  have he := SpecialLinearGroup.scalar_eq_self_of_mem_center hc 0
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 1 1) he
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq] at hh
  exact (by decide : (2:F) ≠ 4) hh

theorem hom : ∃ f : Binary.J →* Q, f (Fano.gen 0) ≠ 1 := by
  obtain ⟨e,he,hs⟩ := Fano.enumerate
  obtain ⟨f,hf,_⟩ := Fano.correct.represent e he hs images generators images_zero images_step
  exact ⟨f,by rw [hf];exact generators_nonzero⟩

end Projective

end Plane

end Septic.Price
