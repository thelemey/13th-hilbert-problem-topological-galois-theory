import Septic.HasseReduction
import Septic.NinetyTransit

/-! Записка 55. §2. Транзитивность действия на метках и делимость порядка группы на семь. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Equiv MulAction Ninety

include hz in
theorem permuting (σ : M ≃ₐ[k⟮t⟯] M) :
    ∃ g ∈ group k t z, ∀ i, σ (z i) = z (g i) := by
  have hh (i : Label) : ∃ j, z j = σ (z i) := by
    apply hz.all
    simpa only [Septic.f,map_add,map_mul,map_one,map_pow,fixes σ,map_zero]
      using congrArg σ (hz.roots i)
  obtain ⟨g,hg⟩ := perm_of_preserves hz.inj σ σ.injective hh
  exact ⟨g,member.mpr ⟨σ,hg⟩,hg⟩

noncomputable def parameter (k : Type) [Field k] [Algebra k M] (t : M) : k⟮t⟯ :=
  ⟨t,mem_adjoin_simple_self k t⟩

theorem top_parameter (k : Type) [Field k] [Algebra k M] (t : M) :
    k⟮parameter k t⟯ = ⊤ := by
  let R := k⟮t⟯
  apply IntermediateField.map_injective R.val
  rw [adjoin_map,Set.image_singleton]
  ext a
  exact ⟨fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩,by rintro ⟨u,_,rfl⟩;exact u.property⟩

include ht in
theorem trans_parameter : Transcendental k (parameter k t) :=
  fun ha => ht (ha.algHom k⟮t⟯.val)

theorem eval_family {K : Type} [Field K] [Algebra K M] (a : K) (x : M) :
    aeval x (family a) = Septic.f (algebraMap K M a) (algebraMap K M a)
      ((algebraMap K M a)^6) x := by simp [family,septic,Septic.f]

include hz in
theorem root_eval (k : Type) [Field k] [Algebra k M] (i : Label) :
    aeval (z i) (family (parameter k t)) = 0 := by
  rw [eval_family]
  exact hz.roots i

include ht hz in
theorem transitive [IsAlgClosed k] [CharP M 17] [IsGalois k⟮t⟯ M] :
    IsPretransitive (group k t z) Label := by
  constructor
  intro i j
  have hh : aeval (z j) (minpoly k⟮t⟯ (z i)) = 0 := by
    rw [← minimal (trans_parameter ht) (top_parameter k t) (root_eval hz k i)]
    exact root_eval hz k j
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root'
    (IsGalois.integral k⟮t⟯ (z i)).isAlgebraic hh
  obtain ⟨g,hg,hg'⟩ := permuting hz σ
  exact ⟨⟨g,hg⟩,hz.inj ((hg' i).symm.trans hσ)⟩

theorem seven_dvd (H : Subgroup (Perm Label)) (h : IsPretransitive H Label) :
    7 ∣ Nat.card H := by
  have hd := (stabilizer H (0:Label)).index_dvd_card
  rw [index_stabilizer,orbit_eq_univ,Set.ncard_univ] at hd
  simpa [Label] using hd

end Septic.HasseWitt
