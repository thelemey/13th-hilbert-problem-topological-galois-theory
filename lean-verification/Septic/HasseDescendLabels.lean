import Septic.SignedAction

/-! Записка 55. §7. Сравнение двух реализаций поля корней на общей нумерации. Не требуется продолжать автоморфизмы на алгебраическое замыкание. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {E M Ω R : Type} [Field E] [Field M] [Field Ω] [Field R] [Algebra E Ω]
    [Algebra R M] {x : Label → Ω} {y : Label → M} {a b c : E}
    (j : M →+* Ω) (π : A7 ≃* (M ≃ₐ[R] M))
    (hπ : ∀ g i, π g (y i) = y (g • i)) (hy : ∀ i, j (y i) = x i)
    (hE : ∀ u : E, ∃ d : R, j (algebraMap R M d) = algebraMap E Ω u)

include hπ hy hE

theorem compare_labels (g : A7) (σ : labelField E x ≃ₐ[E] labelField E x)
    (hσ : ∀ i, σ (labelIn E x i) = labelIn E x (g • i))
    (u : labelField E x) : ∃ v : M, j v = u.val ∧ j (π g v) = (σ u).val := by
  refine adjoin_induction E (s:=Set.range x)
    (p:=fun w hw => ∃ v : M, j v = w ∧ j (π g v) = (σ ⟨w,hw⟩).val)
    ?_ ?_ ?_ ?_ ?_ u.property
  · rintro _ ⟨i,rfl⟩
    refine ⟨y i,hy i,?_⟩
    change j (π g (y i)) = (σ (labelIn E x i)).val
    rw [hπ,hσ]
    exact hy _
  · intro w
    obtain ⟨d,hd⟩ := hE w
    refine ⟨algebraMap R M d,hd,?_⟩
    rw [(π g).commutes,hd]
    exact (congrArg Subtype.val (σ.commutes w)).symm
  · rintro w z hw hz ⟨s,hs,hs'⟩ ⟨t,ht,ht'⟩
    refine ⟨s+t,by rw [map_add,hs,ht],?_⟩
    rw [map_add,map_add,hs',ht']
    exact (congrArg Subtype.val (map_add σ ⟨w,hw⟩ ⟨z,hz⟩)).symm
  · rintro w hw ⟨s,hs,hs'⟩
    refine ⟨s⁻¹,by rw [map_inv₀,hs],?_⟩
    rw [map_inv₀,map_inv₀,hs']
    exact (congrArg Subtype.val (map_inv₀ σ ⟨w,hw⟩)).symm
  · rintro w z hw hz ⟨s,hs,hs'⟩ ⟨t,ht,ht'⟩
    refine ⟨s*t,by rw [map_mul,hs,ht],?_⟩
    rw [map_mul,map_mul,hs',ht']
    exact (congrArg Subtype.val (map_mul σ ⟨w,hw⟩ ⟨z,hz⟩)).symm

theorem descend_labels [IsAlgClosed Ω] [CharZero E] [CharZero Ω]
    (hx : RootLabels (algebraMap E Ω a) (algebraMap E Ω b) (algebraMap E Ω c) x)
    (hd : delta x ∈ Set.range (algebraMap E Ω)) {u : Ω}
    (hu : u ∈ labelField E x) (hv : ∃ d : R, j (algebraMap R M d) = u) :
    u ∈ Set.range (algebraMap E Ω) := by
  obtain ⟨_,_⟩ := label_galois hx
  let z : labelField E x := ⟨u,hu⟩
  have hh : z ∈ Set.range (algebraMap E (labelField E x)) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨p,hp⟩ := perm_of_roots hx.lift_K σ ⟨σ.commutes a,σ.commutes b,σ.commutes c⟩
    have hg : p ∈ A7 := by
      apply (delta_fixed_iff hx.lift_K.inj p).mp
      rw [← map_delta_perm σ p hp]
      obtain ⟨d,he⟩ := hd
      have hh : delta (labelIn E x) = algebraMap E (labelField E x) d :=
        Subtype.ext ((delta_label E x).trans he.symm)
      rw [hh,σ.commutes]
    obtain ⟨v,hv',he⟩ := compare_labels j π hπ hy hE ⟨p,hg⟩ σ hp z
    obtain ⟨d,hd'⟩ := hv
    have he' : v = algebraMap R M d := j.injective (hv'.trans hd'.symm)
    apply Subtype.ext
    rw [← he,he',(π _).commutes,hd']
  obtain ⟨v,hv'⟩ := hh
  exact ⟨v,congrArg Subtype.val hv'⟩

end Septic.HasseWitt
