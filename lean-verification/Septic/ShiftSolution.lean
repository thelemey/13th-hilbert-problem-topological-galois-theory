import Septic.CommonWitness

/-! Записка 42, следствие 6. Достаточность единого свидетеля.
Для этого направления достаточно одного равенства при t ≠ 0. -/
namespace Septic
open IntermediateField Cardinal

theorem independent_pair {k E : Type} [Field k] [Field E] [Algebra k E]
    (he : Algebra.trdeg k E = 3) : ∃ t h : E, AlgebraicIndependent k ![t,h] := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis k E
  have hh : #(Fin 2) ≤ #s := by
    rw [hb.cardinalMk_eq_trdeg,he,Cardinal.mk_fin]
    norm_num
  obtain ⟨v⟩ := (Cardinal.le_def _ _).mp hh
  have hi := hb.1.comp v v.injective
  let y := (Subtype.val : s → E) ∘ v
  have hv : ![y 0,y 1] = y := by funext i; fin_cases i <;> rfl
  exact ⟨y 0,y 1,hv.symm ▸ (show AlgebraicIndependent k y from hi)⟩

theorem compression_of_scaled {k F P : Type} [Field k] [Field F] [Field P]
    [Algebra k P] [Algebra k F] [Algebra F P] [IsScalarTower k F P] [CharZero P]
    (τ : A7 ≃* (P ≃ₐ[F] P)) {y : Label → P} (hy : ∀ g i, τ g (y i) = y (g • i))
    (hi : Function.Injective y) {t : P} (ht : t ≠ 0) (hf : ∀ g, τ g t = t)
    {u : Triple} (hw : wedge k ((fun i => t * y i) ∘ u) = 0) : HasCompression k τ := by
  let w (i : Label) := t * y i
  have hs (g : A7) (i : Label) : τ g (w i) = w (g • i) := by
    unfold w
    rw [map_mul,hf,hy]
  have hr : Realizes k w := fun g => ⟨(τ g).restrictScalars k,hs g⟩
  refine ⟨adjoin k (Set.range w),(triple_criterion hr u).mp
    ((wedge_zero_iff_dependent k _).mp hw),
    fun g _ hz => stable_values ((τ g).restrictScalars k) g (hs g) hz,?_⟩
  intro g hg
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro i
  exact hi (mul_left_cancel₀ ht ((hs g i).symm.trans (hg (w i)
    (subset_adjoin k _ (Set.mem_range_self i)))))

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K : IntermediateField k Ω} {L F : IntermediateField K Ω}

omit [CharZero Ω] in
theorem parameter_tower (F : IntermediateField K Ω) : IsScalarTower k F Ω :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] parameter_tower

theorem solution_of_shifts [IsGalois K L] (ht : Tower K (F.restrictScalars k))
    (hk : Algebra.trdeg k K = 3) (τ : A7 ≃* (composite L F ≃ₐ[F] composite L F))
    {y : Label → composite L F} (hy : ∀ g i, τ g (y i) = y (g • i))
    (hi : Function.Injective y) (hs : AllShifts k K y) : SolvableByTower K L := by
  obtain ⟨t,h,ha⟩ := independent_pair hk
  let u : Triple := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext
    (congrArg (fun z : Label => z.val) h)⟩
  have hn : algebraMap K (composite L F) t ≠ 0 := (map_ne_zero _).mpr (ha.ne_zero 0)
  have he (g : A7) : τ g (algebraMap K (composite L F) t) = algebraMap K (composite L F) t := by
    rw [IsScalarTower.algebraMap_apply K F (composite L F), (τ g).commutes]
  have hc := compression_of_scaled τ hy hi hn he (hs t h ha u).1
  letI := isGalois_composite L F
  obtain ⟨S,hS,z,hz,hp⟩ := primitive_of_compression τ hc
  let B := F.restrictScalars k
  have hd : Step B ((stageField L B).restrictScalars k) :=
    step_of_primitive B (stageField L B) S hS hz hp
  rw [stageField_eq] at hd
  exact ⟨_,ht.snoc hd,le_sup_right⟩

end Septic
