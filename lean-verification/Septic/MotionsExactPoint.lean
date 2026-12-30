import Septic.MotionsSharpPoint
import Septic.MotionsReturnAction
import Septic.MotionsFiniteOverRoots

/-! Записка 61. §6. Любая точка полного прообраза на малой модели достигает точной границы с продолжением действия. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {L k E M I J : Type} [Field L] [Field k] [Field E] [Field M]
    [Algebra L E] [Algebra k E] [Algebra L M] [Algebra k M] [Algebra E M]
    [IsScalarTower k E M] [IsScalarTower L E M]
    {A : I × J → k} {z : I → M}
variable {K : Type} [Field K] [Algebra K k] [Algebra K L] [Algebra K M]
    [IsScalarTower K k M]
variable {F H : Type} [Field F] [Group H] [Algebra F K] [Algebra F L] [Algebra F M]
    [IsScalarTower F K L] [IsScalarTower F K M] [IsScalarTower K L M] [IsScalarTower F L M]
    {d n e : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) F)} {B : Finset (MvPolynomial T F)}
    {x : Fin n → L} {v : Fin d × T → k} {w : Fin d → M}
    {σ : H →* (E ≃ₐ[k] E)} {ρ : H →* (L ≃ₐ[K] L)}
open Polynomial
variable [Algebra F k] [IsScalarTower F k M] [Algebra K E]
    [IsScalarTower K k E] [IsScalarTower K L E] {m : ℕ} {f : E[X]}

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 1300000 in
theorem QuotientModel.exact_point [Infinite F] [CharZero E] [CharZero M] [IsAlgClosed M] [IsAlgClosed K]
    (h : QuotientModel G i e T B) (hf : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ a, eval (algebraMap L E (x a)) f = 0)
    (hr : n-1-(d+1) ≤ m) (hl : d+1+1 < n)
    (hg : adjoin k (Set.range (algebraMap L E)) = ⊤)
    (hs : ∀ s a, σ s (algebraMap L E a) = algebraMap L E (ρ s a))
    (hu : ∀ s, ∃ g : G, ∀ l, ρ s (x l) = x (g.val l))
    (hv : IsTranscendenceBasis K v) (ha : AlgebraicIndependent L (algebraMap k M ∘ v))
    (hw : PlaneCut (powerPlane d x) (algebraMap k M ∘ v) (Fin.cons 1 w)) :
    let D := adjoin E (Set.range w)
    let Q := planePoly (Fin.cons 1 (innerPoint E w))
    let y := values (algebraMap E D ∘ (algebraMap L E ∘ x)) Q
    FiniteDimensional E D ∧ Q.Monic ∧ Q.natDegree = d+1 ∧ Q.coeff 0 = 0 ∧
      adjoin E (Set.range Q.coeff) = ⊤ ∧ Varies y ∧
      (∀ a b, y b ≠ y a → affRank k y a b = n-1-(d+1)) ∧
      ∃ r : H →* (D ≃ₐ[k] D), (∀ s a, r s (algebraMap E D a) = algebraMap E D (σ s a)) ∧
        ∀ s, Q.map (r s).toRingEquiv.toRingHom = Q := by
  intro D Q y
  have hd : d+1 < n := by omega
  obtain ⟨hiw,hfin⟩ := (h.plane_cut (powerPlane_independent hi hd) ha).2.2.2 w hw
  letI : FiniteDimensional E D := finite_over_roots (E:=E) hfin
  have hy := hf.full_model (F:=K) hi hx hd hr hiw
  obtain ⟨r,ht,hu'⟩ := h.return_action hi hl hg hs hu hv ha hw hy
  obtain ⟨hm,hdeg,h0⟩ := planePoly_monic (innerPoint E w)
  have he : adjoin E (Set.range Q.coeff) = ⊤ :=
    (planePoly_field E (innerPoint E w)).trans (inner_generate E w)
  obtain ⟨hvar,hsharp⟩ := hf.sharp_point ((algebraMap L E).injective.comp hi) hx hd hr
    (h.return_rank (E:=E) ha hw)
  exact ⟨inferInstance,hm,hdeg,h0,he,hvar,hsharp,r,ht,planePoly_fixed hu'⟩

end Septic.Motions
