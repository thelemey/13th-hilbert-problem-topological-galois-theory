import Septic.MonodromyInvariant
import Septic.Simple
import Septic.MonodromyRank
import Septic.MonodromySmall
import Septic.MonodromyClosure

/-! Записка 53. Усреднение регулярных форм и каноническое дополнение к инвариантной части. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {z : E}
variable {δ : Derivation k E E}
variable {G : Type} [Group G] [Fintype G]

noncomputable def mean (π : G ≃* (M ≃ₐ[E] M)) : M →ₗ[k] M :=
  (Fintype.card G:k)⁻¹ • ∑ g : G, ((π g).restrictScalars k).toLinearMap

theorem mean_apply (π : G ≃* (M ≃ₐ[E] M)) (a : M) :
    mean π a = (Fintype.card G:k)⁻¹ • ∑ g, π g a := by
  rw [mean,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

noncomputable def nt (π : G ≃* (M ≃ₐ[E] M)) (d : Derivation k M M) :
    Submodule k (regularSpace d) :=
  LinearMap.ker ((mean π).domRestrict (regularSpace d))

variable [IsGalois E M]

theorem mean_mem (π : G ≃* (M ≃ₐ[E] M)) (a : M) : mean π a ∈ E := by
  letI := Finite.of_equiv G π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  rw [mean_apply]
  apply E.toSubalgebra.toSubmodule.smul_mem
  have hh : (∑ g, π g a) ∈ Set.range (algebraMap E M) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨r,rfl⟩ := π.surjective σ
    rw [map_sum]
    simpa only [Equiv.coe_mulLeft,map_mul,AlgEquiv.mul_apply] using
      Equiv.sum_comp (Equiv.mulLeft r) (fun g => π g a)
  obtain ⟨b,hb⟩ := hh
  rw [← hb]
  exact b.property

omit [IsGalois E M] in
theorem mean_fixed [CharZero k] (π : G ≃* (M ≃ₐ[E] M)) (ha : a ∈ E) : mean π a = a := by
  have hh (g : G) : π g a = a := (π g).commutes (⟨a,ha⟩ : E)
  rw [mean_apply]
  simp only [hh,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul k,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne'),one_smul]

theorem mean_regular [CharZero M] [IsAlgClosed k]
    (π : G ≃* (M ≃ₐ[E] M)) (h : CurveField k M) (ha : Adapted d δ z)
    (hr : RegularForm d a) : RegularForm d (mean π a) := by
  letI := Finite.of_equiv G π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have he : ExtendsDerivation δ d := ha.agrees
  have hr' (g : G) : RegularForm d (π g a) :=
    RegularForm.pullback h h ((π g).restrictScalars k).toAlgHom ha.ne
      (fun t => (he.commutes (π g) t).symm) hr
  rw [mean_apply,Finset.smul_sum]
  exact regular_sum hr' (fun _ => (Fintype.card G:k)⁻¹)

end Septic.Monodromy

/-! Записка 53. Ядро усреднения даёт дополнение нужной размерности. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {z : E}
variable {δ : Derivation k E E}
variable {G : Type} [Group G] [Fintype G]

variable [IsGalois E M] [CharZero k] [CharZero M] [IsAlgClosed k]
    (π : G ≃* (M ≃ₐ[E] M)) (h : CurveField k M) (ha : Adapted d δ z)
include h ha

theorem nt_complement : IsCompl (fromBase d E) (nt π d) := by
  let L : regularSpace d →ₗ[k] fromBase d E :=
    { toFun := fun a => ⟨⟨mean π a.val,mean_regular π h ha a.property⟩,mean_mem π a.val⟩
      map_add' := fun a b => Subtype.ext (Subtype.ext (map_add (mean π) _ _))
      map_smul' := fun c a => Subtype.ext (Subtype.ext (map_smul (mean π) _ _)) }
  have he : LinearMap.ker L = nt π d := by
    ext a
    change L a = 0 ↔ mean π a.val = 0
    exact ⟨fun hh => congrArg (fun x : fromBase d E => x.val.val) hh,
      fun hh => Subtype.ext (Subtype.ext hh)⟩
  rw [← he]
  exact LinearMap.isCompl_of_proj (fun x => Subtype.ext (Subtype.ext
    (mean_fixed π (mem_fromBase.mp x.property))))

theorem nt_dimension (hc : CurveField k E) :
    finrank k (nt π d) + gapGenus k E = gapGenus k M := by
  obtain ⟨_,hg⟩ := h.regular_dimension ha.ne
  rw [← ha.dimension h hc,Submodule.finrank_add_eq_of_isCompl (nt_complement π h ha).symm,hg]

end Septic.Monodromy

/-! Записка 53. Пороги 270 и 272 для удвоенного ранга разности на дополнении к инвариантным формам. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {π : A7 ≃* (M ≃ₐ[E] M)} {z : E}
variable {δ : Derivation k E E}
variable {W : Submodule k (regularSpace d)}

variable [CharZero k] [CharZero M] [CharZero X] [IsAlgClosed k] [IsGalois E M]
    (h : CurveField k M) (hc : CurveField k E)
    (ha : Adapted d δ z) (hw : IsCompl (fromBase d E) W)
    (hp : Compatible π u v) (hn : u ≠ v)

include h ha hw hp hn
theorem small_injective (hg : gapGenus k M < 271) :
    Function.Injective (difference u v z.val W) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a hm
  have he : pull d u z.val a.val.val = pull d v z.val a.val.val :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hm)
  have hf : a.val ∈ fromBase d E := mem_fromBase.mpr (hp.small hn h hg ha.unit he)
  exact Subtype.ext (Submodule.disjoint_def.mp hw.disjoint a.val hf a.property)

include hc

set_option maxHeartbeats 550000 in
theorem rank_thresholds :
    let r := finrank k (LinearMap.range (difference u v z.val W))
    270 ≤ 2*r ∧ (gapGenus k M < 271 → 272 ≤ 2*r) ∧ (0 < gapGenus k E → 272 ≤ 2*r) := by
  intro r
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨hl,he,hu⟩ := Threshold.genus_bounds π h
  have hb := rank_lower h hc ha hw hn (by omega)
  change gapGenus k M ≤ r + _ + _ at hb
  by_cases hg : gapGenus k M < 271
  · have hh : r + gapGenus k E = gapGenus k M := by
      have hh : r = finrank k W := LinearMap.finrank_range_of_inj
        (f:=difference u v z.val W) (small_injective h ha hw hp hn hg)
      rw [hh]
      exact complementary h hc ha hw
    omega
  have hn' := hc.hurwitz_bound h
  have hd : finrank E M = 2520 := by
    rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr π.toEquiv,order_A7]
  rw [hd,Nat.cast_ofNat] at hn'
  omega

theorem different_on_complement :
    (forms d u z.val).domRestrict W ≠ (forms d v z.val).domRestrict W := by
  intro he
  have hz : difference u v z.val W = 0 := by
    apply LinearMap.ext
    intro w
    exact sub_eq_zero.mpr (LinearMap.congr_fun he w)
  have hh := (rank_thresholds h hc ha hw hp hn).1
  rw [hz,LinearMap.range_zero,finrank_bot] at hh
  omega

end Septic.Monodromy

/-! Записка 53. Геометрическая часть ранговых оценок на регулярных дифференциалах с нулевым средним. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {z : E}
variable {δ : Derivation k E E}

variable [CharZero k] [CharZero M] [CharZero X] [IsAlgClosed k] [IsGalois E M]
    (π : A7 ≃* (M ≃ₐ[E] M)) (h : CurveField k M) (ha : Adapted d δ z)
include π h ha

omit π [IsAlgClosed k] [IsGalois E M] in
theorem moved_injective (W : Submodule k (regularSpace d)) (hn : closedImage u ≠ closedImage v) :
    Function.Injective (difference u v z.val W) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro a hm
  have he : forms d u z.val a.val = forms d v z.val a.val :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hm)
  have hd := ha.unit.trans_ne one_ne_zero
  have he' : forms d u z.val a.val = 0 := Submodule.disjoint_def.mp
    (disjoint_ranges h hd hn) _ ⟨a.val,rfl⟩ ⟨a.val,he.symm⟩
  apply Subtype.ext
  apply forms_injective u ha.parameter hd
  exact he'.trans (map_zero (forms d u z.val)).symm

theorem moved_rank (hn : closedImage u ≠ closedImage v) :
    finrank k (LinearMap.range (difference u v z.val (nt π d))) + gapGenus k E =
      gapGenus k M ∧ 136 ≤ finrank k (LinearMap.range (difference u v z.val (nt π d))) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have he := nt_dimension π h ha (Threshold.base_curve (D:=E) h)
  rw [LinearMap.finrank_range_of_inj (f:=difference u v z.val (nt π d))
    (moved_injective h ha (nt π d) hn)]
  have hl := Threshold.genus_gap π h
  exact ⟨he,by omega⟩

omit ha [CharZero X] in
theorem nt_exists :
    ∃ (d : Derivation k M M) (δ : Derivation k E E) (z : E),
      Adapted d δ z ∧ finrank k (nt π d) + gapGenus k E = gapGenus k M ∧
      136 ≤ finrank k (nt π d) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hc := Threshold.base_curve (D:=E) h
  obtain ⟨d,δ,z,hd⟩ := adapted h hc
  have he := nt_dimension π h hd hc
  have hl := Threshold.genus_gap π h
  exact ⟨d,δ,z,hd,he,by omega⟩

theorem unequal_rank (hp : Compatible π u v) (hn : u ≠ v) :
    let r := finrank k (LinearMap.range (difference u v z.val (nt π d)))
    270 ≤ 2*r ∧ (gapGenus k M < 271 → 272 ≤ 2*r) ∧ (0 < gapGenus k E → 272 ≤ 2*r) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  exact rank_thresholds h (Threshold.base_curve h) ha (nt_complement π h ha) hp hn

end Septic.Monodromy
