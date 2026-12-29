import Septic.MonodromyOrbit
import Septic.MonodromyAction
import Septic.MonodromyGeometry
import Septic.MonodromyDouble
import Septic.MonodromyBase

/-! Записка 53. §8. Безусловная геометрическая инъекция гиперплоскости с коэффициентами в голоморфной части. -/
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

include hy

omit [CharZero k] [CharZero X] [Fintype ι] [Nontrivial ι] [Fintype Γ] in
theorem orbit_equivariant (d : Derivation k C C) (s : C)
    (W : Submodule k (regularSpace d)) (g : Γ) (i : ι) (w : W) :
    acts σ g ((forms d (y i) s).domRestrict W w) =
      (forms d (y (g • i)) s).domRestrict W w := by
  change push (σ g).toAlgHom (pull d (y i) s w.val.val) = pull d (y (g • i)) s w.val.val
  rw [push_pull,show (σ g).toAlgHom.comp (y i) = y (g • i) from AlgHom.ext (hy g i)]

include ht h hf hc hn ho

theorem orbit_injective (ha : Adapted d δ z) (W : Submodule k (regularSpace d)) :
    Function.Injective ((combine (fun i => (forms d (y i) z.val).domRestrict W)).domRestrict
      (aug k ι W)) := by
  apply combine_injective _ (acts σ) (orbit_equivariant hy d z.val W) ht
  intro i j hij w hw
  have he := hull_separation hy ht h hf hc hn o ho hij
  have hi := moved_injective h.curve ha W he
  apply hi
  rw [map_zero]
  exact sub_eq_zero.mpr hw

omit ho hy in
theorem orbit_exists [IsAlgClosed k] (hj : C ≤ below σ (stabilizer Γ o)) :
    ∃ (E : IntermediateField k C) (π : A7 ≃* (C ≃ₐ[E] C))
      (d : Derivation k C C) (δ : Derivation k E E) (z : E) (y : ι → C →ₐ[k] X),
      IsGalois E C ∧ (∀ g (x : C), (π g x).val = ρ g x.val) ∧ Adapted d δ z ∧
      y o = C.val ∧ (∀ g i a, σ g (y i a) = y (g • i) a) ∧
      136 * (Fintype.card ι - 1) ≤ finrank k (aug k ι (nt π d)) ∧
      Function.Injective ((combine (fun i => (forms d (y i) z.val).domRestrict (nt π d))).domRestrict
        (aug k ι (nt π d))) := by
  letI : IsPretransitive Γ ι := isPretransitive_of_is_two_pretransitive
  obtain ⟨y,ho,hy⟩ := orbit_maps o hj
  obtain ⟨E,π,hg,hp⟩ := h.group
  obtain ⟨d,δ,z,ha,_,hl⟩ := nt_exists π h.curve
  letI := (h.curve.regular_dimension ha.ne).1
  refine ⟨E,π,d,δ,z,y,hg,hp,ha,ho,hy,?_,orbit_injective ht h hf hc hn o ho hy ha _⟩
  rw [aug_rank,mul_comm 136]
  exact Nat.mul_le_mul_left _ hl

end Septic.Monodromy
