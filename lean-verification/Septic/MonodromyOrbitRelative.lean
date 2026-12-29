import Septic.MonodromyOrbitForms
import Septic.MonodromyTrace
import Septic.MonodromyPositive

/-! Записка 53. §8. Разделение двух экземпляров ядра усреднения на общем слое и обе оценки в представлении. -/
namespace Septic.Monodromy
attribute [local instance 2000] Semiring.toModule
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Fintype Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
open MulAction
variable {ρ σ} {ι : Type} [MulAction Γ ι] {y : ι → C →ₐ[k] X} {i j : ι}
open Module KaehlerDifferential
open scoped KaehlerDifferential
variable {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}
    {d : Derivation k C C} {δ : Derivation k E E} {z : E} [CharZero k] [CharZero X]
    [Fintype ι] [Nontrivial ι]

variable (ht : IsMultiplyPretransitive Γ ι 2)
    (h : FaithfulCurve ρ C) (hf : (⊤ : IntermediateField k X).FG)
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x))
    (hn : ∀ B, FaithfulCurve ρ B → ¬ B ≤ below σ ⊤)
    (o : ι) (ho : y o = C.val) (hy : ∀ g i a, σ g (y i a) = y (g • i) a)

variable {N : IntermediateField k X} {n : ℕ}
    (ha : Adapted d δ z) (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
    (hr : algebraicClosure N X = ⊥) (hd : Algebra.trdeg k N = n)
    (hk : ∀ g a, a ∈ N → ρ g a = a)

noncomputable abbrev along (N : IntermediateField k X) (y : ι → C →ₐ[k] X)
    (π : A7 ≃* (C ≃ₐ[E] C)) (d : Derivation k C C) (z : E) (i : ι) :=
  (relative N).comp (sliceForms (y i) π d z)

include ho hy ht hc hp

omit [CharZero k] [CharZero X] [Fintype Γ] [Fintype ι] [Nontrivial ι] in
theorem orbit_commute (i : ι) (g : A7) (a : C) : ρ g (y i a) = y i (π g a) := by
  letI : IsPretransitive Γ ι := isPretransitive_of_is_two_pretransitive
  obtain ⟨r,rfl⟩ := exists_smul_eq Γ o i
  rw [← hy,← hy,ho,hc]
  exact congrArg (σ r) (hp g a).symm

include h hf hn ha hr hd hk

omit [Fintype ι] [Nontrivial ι] in
theorem orbit_distinct (i j : ι) (hij : i ≠ j) (w : nt π d)
    (hw : along N y π d z i w = along N y π d z j w) : w = 0 := by
  have he := hull_separation hy ht h hf hc hn o ho hij
  have hu := orbit_commute ht hc o ho hy hp i
  have hv := orbit_commute ht hc o ho hy hp j
  apply moved_injective h.curve ha (nt π d) he
  rw [map_zero]
  apply (relative_difference h.curve ha hu hv hr hd hk w).mp
  change relative N (sliceForms (y i) π d z w - sliceForms (y j) π d z w) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hw

variable {V : Type} [AddCommGroup V] [Module k V] {U U' : Submodule k V}
    (P : Γ →* (U ≃ₗ[k] U)) (L : Ω[X⁄N] →ₗ[k] U)
    (hi : ∀ i j, i ≠ j → Set.InjOn L (↑(LinearMap.range (along N y π d z i) ⊔
      LinearMap.range (along N y π d z j)) : Set Ω[X⁄N]))
    (htp : ∀ g i w, P g (L (along N y π d z i w)) = L (along N y π d z (g • i) w))
include hi

omit [Fintype ι] [Nontrivial ι] in
theorem orbit_pair (i j : ι) (hij : i ≠ j) (w : nt π d)
    (hw : L (along N y π d z i w) = L (along N y π d z j w)) : w = 0 :=
  orbit_distinct ht h hf hc hn o ho hy ha hp hr hd hk i j hij w
    (hi i j hij (Submodule.mem_sup_left ⟨w,rfl⟩) (Submodule.mem_sup_right ⟨w,rfl⟩) hw)

include htp

theorem orbit_embedding :
    Function.Injective ((combine (fun i => L.comp (along N y π d z i))).domRestrict
      (aug k ι (nt π d))) :=
  combine_injective _ P htp ht (orbit_pair ht h hf hc hn o ho hy ha hp hr hd hk L hi)

theorem orbit_bounds [FiniteDimensional k V] [IsAlgClosed k] [IsGalois E C]
    {T : Γ →* (V ≃ₗ[k] V)} (c : Conjugate U U')
    (hu : ∀ g (x : U), (P g x).val = T g x.val)
    (hs : ∀ g x, c.op (T g x) = T g (c.op x)) (g : Γ) :
    272 * (Fintype.card ι - 1) ≤ finrank k V ∧
    272 * (Fintype.card ι - Nat.card (Cycles (MulAction.toPerm g : Equiv.Perm ι))) ≤ defect T g := by
  letI := (h.curve.regular_dimension ha.ne).1
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E C
  have he := nt_dimension π h.curve ha (Threshold.base_curve (D:=E) h.curve)
  have hl := Threshold.genus_gap π h.curve
  exact c.two_bounds P hu hs (fun i => L.comp (along N y π d z i)) htp ht
    (orbit_pair ht h hf hc hn o ho hy ha hp hr hd hk L hi) (by omega) g

end Septic.Monodromy
