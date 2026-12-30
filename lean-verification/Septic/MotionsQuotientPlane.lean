import Septic.MotionsProjectiveQuotient
import Septic.MotionsFiniteLinearCuts
import Septic.MotionsLinearSection

/-! Записка 61. §6. Ограничение проективной модели фактора на произвольную плоскость над полем определения. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}

noncomputable def planeCoordinates (U : Fin (d+1) → Fin n → L) (l : Fin n) :
    MvPolynomial (Fin (d+1)) L := ∑ j, C (U j l) * X j

noncomputable def planeForms (U : Fin (d+1) → Fin n → L)
    (T : Finset (MvPolynomial (Fin n) k)) (p : T) : MvPolynomial (Fin (d+1)) L :=
  aeval (planeCoordinates U) p.val

theorem planeForms_eval (U : Fin (d+1) → Fin n → L)
    (v : Fin (d+1) → M) (p : T) :
    aeval v (planeForms U T p) = orbitValues T (combination U v) p := by
  let f := (aeval (R:=L) v).restrictScalars k
  have he (l : Fin n) : f (planeCoordinates U l) = combination U v l := by
    change aeval v (∑ j, C (U j l) * X j) = _
    simp only [combination,map_sum,map_mul,aeval_C,aeval_X,Algebra.smul_def]
  change f (aeval (planeCoordinates U) p.val) = _
  rw [comp_aeval_apply]
  simp only [he,orbitValues]

theorem QuotientModel.plane_degree (h : QuotientModel G i e T B)
    (U : Fin (d+1) → Fin n → L) (p : T) :
    (planeForms U T p).IsHomogeneous (Fintype.card G * e) := by
  have hl (l : Fin n) : (planeCoordinates U l).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun _ _ => IsHomogeneous.C_mul (isHomogeneous_X _ _) _
  simpa only [one_mul] using (h.system.1 p.property).2.aeval (planeCoordinates U) hl

theorem IndependentClasses.varies (hu : IndependentClasses U)
    {v : Fin (d+1) → M} (hv : v ≠ 0) : Varies (combination U v) := by
  by_contra hn
  apply hv
  by_cases hn' : Nonempty (Fin n)
  · obtain ⟨l⟩ := hn'
    exact hu.extend (combination U v l) fun j => by_contra fun he => hn ⟨l,j,he⟩
  exact hu.extend 0 fun j => (hn' ⟨j⟩).elim

theorem QuotientModel.plane_free [Infinite k] (h : QuotientModel G i e T B)
    (hu : IndependentClasses U) : BaseFree M (planeForms U T) := by
  intro v hv
  obtain ⟨p,hp⟩ := h.system.base_free (hu.varies hv)
  exact ⟨p,by rw [planeForms_eval];exact hp⟩

end Septic.Motions
