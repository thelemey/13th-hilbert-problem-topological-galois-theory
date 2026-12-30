import Septic.NinetyRecoverFix
import Septic.NinetyLabelSection

/-! Записка 52. §8. Получение семи меток, восстанавливающих значение q, с сохранением степени и действия. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}
variable {F T : Type} [Field F] [Field T] [Algebra F k] [Algebra F Ω] [Algebra F P]
    [IsScalarTower F k P] {B : IntermediateField F P} [Algebra B T] [Algebra F T]
    [IsScalarTower F B T] {u : Fin 2 → k} {τ : A7 →* (P ≃ₐ[k] P)}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem recovering_labels [IsAlgClosed F] [CharZero P] [CharZero T]
    (hu : IsTranscendenceBasis F u) (hb : AlgebraicIndependent B (algebraMap k P ∘ u))
    {C : IntermediateField F Ω}
    (hc : AlgebraicIndependent C (algebraMap k Ω ∘ u))
    (hC : ∀ (η : Ω ≃ₐ[K] Ω) (a : B), η (algebraMap P Ω a.val) ∈ C)
    (hP : adjoin B (Set.range (algebraMap k P)) = ⊤)
    {σ : A7 →* (B ≃ₐ[F] B)} (hs : ∀ g a, τ g (algebraMap B P a) = algebraMap B P (σ g a))
    {q : B} (hq : Transcendental F q) (hq' : ∀ g, σ g q = q)
    {l : F} (hl : Parameter l) {r y : T} {w : Label → T}
    (hw : adjoin B (Set.range w) = ⊤) (hi : Function.Injective w)
    (hy : ∀ a, f (algebraMap F T l) (w a) = y) (hr : Transcendental B r)
    (hd : finrank B⟮r⟯ T = 90)
    (ha : ∀ g : A7, ∃ γ : T ≃ₐ[F] T, γ r = r ∧
       (∀ a, γ (algebraMap B T a) = algebraMap B T (σ g a)) ∧ ∀ a, γ (w a) = w (g • a)) :
    ∃ (N : IntermediateField P (AlgebraicClosure P)) (s : N) (z : Label → N),
      LabelSection τ (algebraMap F k l) s z ∧ Recovers K q.val z := by
  let R := B⟮r⟯
  let x : R := ⟨r,mem_adjoin_simple_self B r⟩
  have hx : Transcendental B x :=
    (transcendental_algebraMap_iff (algebraMap R T).injective).mp hr
  letI : IsScalarTower F R T := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F B T,IsScalarTower.algebraMap_apply F B R,
      IsScalarTower.algebraMap_apply B R T]
  obtain ⟨N,i,hg,hdeg,hvalue,hlift⟩ := section_intercept hu hb hP hx (simple_generates B r) hq hd
  letI : IsScalarTower F B N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F P N,IsScalarTower.algebraMap_apply F B P,
      IsScalarTower.algebraMap_apply B P N]
  letI : IsScalarTower F k N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F P N,IsScalarTower.algebraMap_apply F k P,
      IsScalarTower.algebraMap_apply k P N]
  letI : FiniteDimensional B⟮r⟯ T := finite_of_finrank_pos (by rw [hd]; decide)
  refine ⟨N,i y,i ∘ w,?_,recovers_of_intercept hc hC q (r:=r) i (fun a => i.commutes a) hvalue hw⟩
  refine ⟨hdeg,labels_generate i hw hg,i.injective.comp hi,?_,?_,?_⟩
  · have hh := congrArg (algebraMap F k) hl
    simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero] using hh
  · rw [← IsScalarTower.algebraMap_apply F k N]
    exact label_values (i.restrictScalars F) hy
  intro g
  obtain ⟨γ,hγ,he,hm⟩ := ha g
  obtain ⟨ν,hν,hj⟩ := hlift (τ g) (σ g) γ (hs g) he hγ (hq' g)
  exact ⟨ν,hν,fun a => (hj (w a)).trans (congrArg i (hm a))⟩

end Septic.Ninety
