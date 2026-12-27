import Septic.BranchDerivation
import Septic.PencilPermutation
import Septic.MappedNormals

/-! Записка 47. Согласованное действие на трёх семействах
градиентов. Координата u на исходной кривой фиксирована. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open IntermediateField Sample

def BranchOrbit (d : Fin 3 → Derivation k M M) (u : M) (U W : Form M) (z : Row M) :=
  ∀ i l, ∃ (φ : M →+* M) (e : Equiv.Perm (Fin 3)), e i = l ∧
    φ ∘ gradientRow d u = gradientRow d u ∧
    (∀ n, φ ∘ familyS d U W z n = familyS d U W z (e n)) ∧
    (∀ n, φ ∘ familyR d U W z n = familyR d U W z (e n)) ∧
    (∀ n, φ ∘ jacobian d (familyJ U W z) n = jacobian d (familyJ U W z) (e n))

theorem RegularPencil.orbit [CharZero k] [CharZero M] [IsAlgClosed M]
    (h : RegularPencil x T U W z) (E : IntermediateField k M) {u : M}
    (hu : u ∈ E) (hm : ∀ i, x i ∈ E) (hx : Function.Injective x)
    (hp : ∀ i, ![a,b,c] i ∈ E) (ht : IsTranscendenceBasis E T)
    (hv : IsTranscendenceBasis k (Sum.elim T ![a,b,c])) (hd : Directions d a b c T) :
    BranchOrbit d u U W z := by
  intro i l
  obtain ⟨σ,hσ⟩ := h.transitive ht (fun n => ⟨⟨_,hm n⟩,rfl⟩) hx i l
  let τ := (σ.restrictScalars E).restrictScalars k
  let φ := σ.toRingEquiv.toRingHom
  have he (y) (hy : y ∈ E) : σ y = y :=
    σ.commutes (algebraMap E (adjoin E (Set.range T)) ⟨y,hy⟩)
  have hy (n) : σ (T n) = T n := σ.commutes ⟨_,subset_adjoin E _ (Set.mem_range_self n)⟩
  have hf : ∀ n y, φ (d n y) = d n (φ y) :=
    directions_fixed hd hv τ hy (fun n => he _ (hp n))
  obtain ⟨hl,hr⟩ := h.fixed σ.toRingEquiv (fun n => he _ (hm n)) hy
  obtain ⟨e,he'⟩ := h.permutation σ.toRingEquiv hl hr
  have ha (n) : mapForm φ (member U W (z n)) = member U W (z (e n)) := by
    rw [member_map,hl,hr,show φ (z n) = z (e n) from he' n]
  refine ⟨φ,e,h.distinct ((he' i).symm.trans hσ),?_,?_,?_,?_⟩
  · rw [gradient_map hf,show φ u = u from he _ hu]
  · intro n
    rw [familyS,kernel_map hf,ha]
    rfl
  · intro n
    have hh : mapForm φ (transpose (member U W (z n))) = transpose (member U W (z (e n))) :=
      congrArg transpose (ha n)
    rw [familyR,kernel_map hf,hh]
    rfl
  · intro n
    rw [jacobian,gradient_map hf,familyJ,familyQ,j_map,ha]
    rfl

end Septic.Diagram
