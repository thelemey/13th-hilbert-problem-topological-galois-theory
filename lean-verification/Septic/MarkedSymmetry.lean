import Septic.InvariantAxis
import Septic.PointedDescent

/-! Записка 49, §6. Семилинейный перенос отмеченных точек.
Сама матрица перехода к короткой форме может меняться при сопряжении. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M}

theorem RegularPencil.map_marked [IsGalois E M] (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) (n : Fin 3)
    (σ : M ≃ₐ[(adjoin E (Set.range z)).restrictScalars k] M) {g : A7}
    (hx : ∀ i, σ (x i) = x (g • i)) (ht : ∀ i, σ (t i) = t (g • i)) (i : Label) :
    let p := markedSeven U W z n x t
    (σ (p i).1,σ (p i).2) = p (g • i) := by
  let B := adjoin E (Set.range z)
  have he (r : M) (hr : r ∈ B) : σ r = r := σ.commutes (⟨_,hr⟩ : B.restrictScalars k)
  have hu (j l) := he _ (h.matrix_over hc n j l)
  have hr := he _ (B.algebraMap_mem (⟨_,(h.descend hc).2.2.1⟩ : E))
  obtain ⟨Q,q,hh⟩ := h.pointed_data hc
  have ha (j) : σ (centered U W z n j) = centered U W z n j := by
    rw [← (hh n).1]
    exact he _ (Q n j).property
  have hb : σ (ordinate U W z n) = ordinate U W z n := by
    rw [← (hh n).2]
    exact he _ (q n).property
  have hs : σ (residualX U W) = residualX U W := hr
  simp only [markedSeven,markedPair,Pointed.image,Pointed.top,Pointed.lead,Pointed.middle,
    alongT,specialize,quad,transpose,map_add,map_mul,map_sub,map_div₀,map_pow,map_ofNat,
    hx,ht,hu,hs,ha,hb]

variable {B F : Type} [Field B] [Algebra B M] [Field F] [Algebra F M]
    [CharZero B] [CharZero M] {S : WeierstrassCurve B} [S.IsElliptic]
    {C : VariableChange M} {V A : WeierstrassCurve M}

theorem permuted_marked [V.IsElliptic] [A.IsElliptic]
    (h₀ : S.j ≠ 0) (h₁ : S.j ≠ 1728) (hs : S.baseChange M = A)
    (hv : (model S.j).baseChange M = V) (hc : C • A = V)
    (p : Label → M × M) (hp : ∀ i, A.toAffine.Nonsingular (p i).1 (p i).2)
    (h : ∀ g : A7, ∃ σ : M ≃ₐ[B] M,
      (∀ i, (σ (p i).1,σ (p i).2) = p (g • i)) ∧
        ∀ x : M, IsAlgebraic F x → IsAlgebraic F (σ x)) :
    Cubic.Permuted F (fun i => changeEquiv hc (Point.some (hp i))) := by
  subst A
  apply permuted_change (P := fun i => Point.some (hp i)) h₀ h₁ hv hc
  intro g
  obtain ⟨σ,hσ,ha⟩ := h g
  refine ⟨σ,fun i => ?_,ha⟩
  rw [Point.map_some,Point.some.injEq]
  exact ⟨congrArg Prod.fst (hσ i),congrArg Prod.snd (hσ i)⟩

end Septic.Diagram
