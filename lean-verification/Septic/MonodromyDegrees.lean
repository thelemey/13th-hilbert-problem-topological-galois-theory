import Septic.ThreeQuadratics
import Septic.CompositeDegree

/-! Записка 53. §7. При расширении базы конечная степень не растёт. Три квадратичных шага остаются тремя квадратичными шагами. -/
namespace Septic.Monodromy
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {K E D F₁ F₀ R B : IntermediateField k X} {L : IntermediateField K X}

theorem degree_change [CharZero X] (h : K ≤ E) (hd : 0 < extensionDegree K D) :
    extensionDegree E D ≤ extensionDegree K D := by
  let A := adjoin K (D : Set X)
  let B := adjoin E (D : Set X)
  letI : Algebra K E := (inclusion h).toAlgebra
  letI : IsScalarTower K E X := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional K A := finite_of_finrank_pos hd
  have hh : A ≤ B.restrictScalars K := adjoin_le_iff.mpr (fun x hx =>
    subset_adjoin E (D : Set X) hx)
  let j : A →ₐ[K] B := inclusion hh
  have hB : adjoin E (Set.range j) = ⊤ := by
    let C := adjoin E (Set.range j)
    have hc : B ≤ C.map B.val := by
      apply adjoin_le_iff.mpr
      intro x hx
      let a : A := ⟨x,subset_adjoin K _ hx⟩
      exact ⟨j a,subset_adjoin E _ (Set.mem_range_self a),rfl⟩
    apply top_le_iff.mp
    intro x _
    obtain ⟨y,hy,he⟩ := hc x.property
    exact (show y = x from Subtype.ext he) ▸ hy
  exact composite_degree_le (j:=j) hB

theorem enlarge_change (E K : IntermediateField k X) (x : X) :
    E ⊔ enlarge K x = enlarge (E ⊔ K) x := by
  unfold enlarge
  rw [restrictScalars_adjoin_eq_sup,restrictScalars_adjoin_eq_sup,sup_assoc]

theorem quadratic_change (E : IntermediateField k X) {x : X} (h : QuadraticOver K x) :
    QuadraticOver (E ⊔ K) x := by
  obtain ⟨a,b,he⟩ := h
  have hk : K ≤ E ⊔ K := le_sup_right
  exact ⟨inclusion hk a,inclusion hk b,he⟩

theorem three_change (E : IntermediateField k X) (h : ThreeQuadratics F₁ F₀) :
    ThreeQuadratics (E ⊔ F₁) (E ⊔ F₀) := by
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := h
  have hh := quadratic_change E hy
  have hu := quadratic_change E hz
  simp only [enlarge_change] at hh hu ⊢
  exact ⟨x,y,z,quadratic_change E hx,hh,hu,rfl⟩

theorem cubic_change [CharZero X] (E : IntermediateField k X)
    (h : D ≤ F₁) (hd : 0 < extensionDegree D F₁) (hb : extensionDegree D F₁ ≤ 3) :
    extensionDegree (E ⊔ D) (E ⊔ F₁) ≤ 3 := by
  have he : (E ⊔ D) ⊔ F₁ = E ⊔ F₁ := by rw [sup_assoc,sup_eq_right.mpr h]
  have hh := (degree_change (show D ≤ E ⊔ D from le_sup_right) hd).trans hb
  rwa [← degree_sup (E ⊔ D) F₁,he] at hh

end Septic.Monodromy
