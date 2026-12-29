import Septic.HasseCechKernel

/-! Записка 55. §3, (4). Комплекс двух карт и индуцированные полулинейные отображения. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

structure Charts (k E : Type) [Field k] [AddCommGroup E] [Module k E] where
  left : Submodule k E
  right : Submodule k E
  overlap : Submodule k E
  left_le : left ≤ overlap
  right_le : right ≤ overlap

namespace Charts

variable (A : Charts k E) (B : Charts k D) {τ : k →+* k}

def boundaries := (A.left ⊔ A.right).comap A.overlap.subtype

abbrev Coh := A.overlap ⧸ A.boundaries

def classOf : A.overlap →ₗ[k] A.Coh := A.boundaries.mkQ

theorem onto : Function.Surjective A.classOf := A.boundaries.mkQ_surjective

theorem zero_iff (x : A.overlap) :
    A.classOf x = 0 ↔ ∃ l ∈ A.left, ∃ r ∈ A.right, l + r = x.val := by
  change Submodule.Quotient.mk x = (0 : A.Coh) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, boundaries,Submodule.mem_comap,
    Submodule.subtype_apply,Submodule.mem_sup]

structure Respects (F : E →ₛₗ[τ] D) : Prop where
  left : ∀ x ∈ A.left, F x ∈ B.left
  right : ∀ x ∈ A.right, F x ∈ B.right
  overlap : ∀ x ∈ A.overlap, F x ∈ B.overlap

variable {A B} {F : E →ₛₗ[τ] D} (h : A.Respects B F)

def Respects.onOverlap : A.overlap →ₛₗ[τ] B.overlap where
  toFun x := ⟨F x.val,h.overlap _ x.property⟩
  map_add' x y := Subtype.ext (map_add F x.val y.val)
  map_smul' c x := Subtype.ext (map_smulₛₗ F c x.val)

theorem Respects.maps_boundary : A.boundaries ≤ B.boundaries.comap h.onOverlap := by
  intro x hx
  change x.val ∈ A.left ⊔ A.right at hx
  change F x.val ∈ B.left ⊔ B.right
  obtain ⟨l,hl,r,hr,he⟩ := Submodule.mem_sup.mp hx
  rw [← he,map_add]
  exact Submodule.add_mem_sup (h.left l hl) (h.right r hr)

def Respects.coh : A.Coh →ₛₗ[τ] B.Coh :=
  A.boundaries.mapQ B.boundaries h.onOverlap h.maps_boundary

theorem Respects.on_class (x : A.overlap) :
    h.coh (A.classOf x) = B.classOf (h.onOverlap x) := rfl

theorem Respects.on_val (x : A.overlap) : (h.onOverlap x).val = F x.val := rfl

end Charts


end Cech

end Septic.HasseWitt
