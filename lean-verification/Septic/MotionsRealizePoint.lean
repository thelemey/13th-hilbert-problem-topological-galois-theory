import Septic.MotionsExactPoint

/-! Записка 61. §6. Выбор точки сечения и переход от поля её координат к подстановке. -/
namespace Septic.Motions
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {F K k L E H : Type} [Field F] [Field K] [Field k] [Field L] [Field E] [Group H]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra F E]
    [Algebra K k] [Algebra K L] [Algebra K E] [Algebra L E] [Algebra k E]
    [IsScalarTower F K k] [IsScalarTower F K L] [IsScalarTower F K E]
    [IsScalarTower F L E] [IsScalarTower F k E] [IsScalarTower K L E] [IsScalarTower K k E]
    {d n e m : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) F)} {B : Finset (MvPolynomial T F)}
    {x : Fin n → L} {v : Fin d × T → k} {f : E[X]}
    {σ : H →* (E ≃ₐ[k] E)} {ρ : H →* (L ≃ₐ[K] L)}

def ExactSection (σ : H →* (E ≃ₐ[k] E)) (x : Fin n → E) (d : ℕ) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (_ : Algebra E R)
      (_ : IsScalarTower k E R) (τ : H →* (R ≃ₐ[k] R)) (Q : R[X]),
      FiniteDimensional E R ∧ Q.Monic ∧ Q.natDegree = d ∧ Q.coeff 0 = 0 ∧
      (∀ s l, τ s (algebraMap E R l) = algebraMap E R (σ s l)) ∧
      (∀ s, Q.map (τ s).toRingEquiv.toRingHom = Q) ∧
      adjoin E (Set.range Q.coeff) = ⊤ ∧
      (∃ i j, values (algebraMap E R ∘ x) Q j ≠ values (algebraMap E R ∘ x) Q i) ∧
      ∀ i j, values (algebraMap E R ∘ x) Q j ≠ values (algebraMap E R ∘ x) Q i →
        affRank k (values (algebraMap E R ∘ x) Q) i j = n-1-d

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 1500000 in
theorem QuotientModel.realize [Infinite F] [CharZero E] [IsAlgClosed K]
    (h : QuotientModel G i e T B) (hf : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ a, eval (algebraMap L E (x a)) f = 0)
    (hr : n-1-(d+1) ≤ m) (hl : d+1+1 < n)
    (hg : adjoin k (Set.range (algebraMap L E)) = ⊤)
    (hs : ∀ s a, σ s (algebraMap L E a) = algebraMap L E (ρ s a))
    (hu : ∀ s, ∃ g : G, ∀ l, ρ s (x l) = x (g.val l))
    (hv : IsTranscendenceBasis K v) (ha : AlgebraicIndependent L (algebraMap k E ∘ v)) :
    ExactSection σ (algebraMap L E ∘ x) (d+1) := by
  let M := AlgebraicClosure E
  letI : Algebra k M := ((algebraMap E M).comp (algebraMap k E)).toAlgebra
  letI : Algebra L M := ((algebraMap E M).comp (algebraMap L E)).toAlgebra
  letI : Algebra K M := ((algebraMap E M).comp (algebraMap K E)).toAlgebra
  letI : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=k) (S:=E) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=L) (S:=E) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=E) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=E) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=k) (A:=M) fun c => by
    rw [IsScalarTower.algebraMap_apply F E M,IsScalarTower.algebraMap_apply F k E];rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=k) (A:=M) fun c => by
    rw [IsScalarTower.algebraMap_apply K E M,IsScalarTower.algebraMap_apply K k E];rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=K) (A:=M) fun c => by
    rw [IsScalarTower.algebraMap_apply F E M,IsScalarTower.algebraMap_apply F K E];rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=L) (A:=M) fun c => by
    rw [IsScalarTower.algebraMap_apply F E M,IsScalarTower.algebraMap_apply F L E];rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=L) (A:=M) fun c => by
    rw [IsScalarTower.algebraMap_apply K E M,IsScalarTower.algebraMap_apply K L E];rfl
  let j := IsScalarTower.toAlgHom L E M
  have ha' : AlgebraicIndependent L (algebraMap k M ∘ v) :=
    ha.map' (f:=j) j.injective
  obtain ⟨w,hw⟩ := (h.plane_cut (powerPlane_independent hi (by omega : d+1 < n)) ha').1
  obtain ⟨hfin,hm,hd,h0,he,hvar,hrk,r,ht,hq⟩ :=
    h.exact_point hf hi hx hr hl hg hs hu hv ha' hw
  exact ⟨adjoin E (Set.range w),inferInstance,_,_,inferInstance,r,_,hfin,hm,hd,h0,ht,hq,he,
    hvar,hrk⟩

end Septic.Motions
