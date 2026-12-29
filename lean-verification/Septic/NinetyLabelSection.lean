import Septic.NinetyRealSection
import Septic.NinetyLabelGeneration

/-! Записка 52. Специализация инвариантной функции с сохранением семи меток и их действия. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] [IsScalarTower k P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {l : k} {y : N} {w : Label → N}

structure LabelSection (τ : A7 →* (P ≃ₐ[k] P)) (l : k) (y : N) (w : Label → N) : Prop where
  degree : finrank P N = 90
  gen : adjoin P (Set.range w) = ⊤
  inj : Function.Injective w
  parameter : Parameter l
  values : ∀ a, f (algebraMap k N l) (w a) = y
  lifts : ∀ g : A7, ∃ ν : N ≃ₐ[k] N,
    (∀ a, ν (algebraMap P N a) = algebraMap P N (τ g a)) ∧ ∀ a, ν (w a) = w (g • a)

variable {F B T : Type} [Field F] [Field B] [Field T]
    [Algebra F B] [Algebra B T] [Algebra F T] [IsScalarTower F B T]
    [Algebra B P] [Algebra F P] [IsScalarTower F B P]
    [Algebra F k] [IsScalarTower F k P] {u : Fin 2 → k}

theorem specialize_labels [IsAlgClosed F] [CharZero P] [CharZero T]
    (hu : IsTranscendenceBasis F u) (hb : AlgebraicIndependent B (algebraMap k P ∘ u))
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
      LabelSection τ (algebraMap F k l) s z := by
  let R := B⟮r⟯
  let x : R := ⟨r,mem_adjoin_simple_self B r⟩
  have hx : Transcendental B x :=
    (transcendental_algebraMap_iff (algebraMap R T).injective).mp hr
  letI : IsScalarTower F R T := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F B T,IsScalarTower.algebraMap_apply F B R,
      IsScalarTower.algebraMap_apply B R T]
  obtain ⟨N,i,hg,hdeg,hlift⟩ := real_section hu hb hP hx (simple_generates B r) hq hd
  letI : IsScalarTower F B N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F P N,IsScalarTower.algebraMap_apply F B P,
      IsScalarTower.algebraMap_apply B P N]
  letI : IsScalarTower F k N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F P N,IsScalarTower.algebraMap_apply F k P,
      IsScalarTower.algebraMap_apply k P N]
  refine ⟨N,i y,i ∘ w,hdeg,labels_generate i hw hg,i.injective.comp hi,?_,?_,?_⟩
  · have hh := congrArg (algebraMap F k) hl
    simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero] using hh
  · rw [← IsScalarTower.algebraMap_apply F k N]
    exact label_values (i.restrictScalars F) hy
  intro g
  obtain ⟨γ,hγ,he,hm⟩ := ha g
  obtain ⟨ν,hν,hj⟩ := hlift (τ g) (σ g) γ (hs g) he hγ (hq' g)
  exact ⟨ν,hν,fun a => (hj (w a)).trans (congrArg i (hm a))⟩

end Septic.Ninety
