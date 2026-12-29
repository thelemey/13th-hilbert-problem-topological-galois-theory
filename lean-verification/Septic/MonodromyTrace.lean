import Septic.MonodromyGeometry
import Septic.MonodromyRestriction

/-! Записка 53. §3–4. Условие нулевого среднего после обратного образа и инъективность на сумме двух образов. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {ω η : Ω[X⁄k]} {N : IntermediateField k X} {n : ℕ} {x : Fin n → X}
variable {G : Type} [Group G] [Fintype G] {E : IntermediateField k M}
  {π : G ≃* (M ≃ₐ[E] M)} {z : E} {δ : Derivation k E E}
  {ρ : G →* (X ≃ₐ[k] X)}

theorem nt_sum [CharZero k] (w : nt π d) : ∑ g, π g w.val.val = 0 := by
  have hh : mean π w.val.val = 0 := w.property
  rw [mean_apply] at hh
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact (smul_eq_zero.mp hh).resolve_left (inv_ne_zero hcard)

theorem forms_trace [CharZero k] (hz : d z.val = 1)
    (hu : ∀ g a, ρ g (u a) = u (π g a)) (w : nt π d) :
    ∑ g, push (ρ g).toAlgHom (forms d u z.val w.val) = 0 := by
  have hz' (g : G) : π g z.val = z.val := (π g).commutes z
  have he (g) : push (ρ g).toAlgHom (forms d u z.val w.val) =
      u (π g w.val.val) • D k X (u z.val) := by
    change push (ρ g).toAlgHom (pull d u z.val w.val.val) = _
    simp only [pull,push_pure,hz,div_one,AlgEquiv.coe_algHom,hu,hz']
  rw [sum_congr rfl (fun g _ => he g),← sum_smul,← map_sum,nt_sum w,map_zero,zero_smul]

variable [CharZero X] [CharZero M] [CharZero k] (h : CurveField k M)
    (ha : Adapted d δ z) (hu : ∀ g a, ρ g (u a) = u (π g a))
    (hv : ∀ g a, ρ g (v a) = v (π g a))
    (hr : algebraicClosure N X = ⊥) (hn : Algebra.trdeg k N = n)
    (hf : ∀ g a, a ∈ N → ρ g a = a)

noncomputable abbrev sliceForms (u : M →ₐ[k] X) (π : G ≃* (M ≃ₐ[E] M))
    (d : Derivation k M M) (z : E) :=
  (forms d u z.val).domRestrict (nt π d)

include h ha hu hv

omit [CharZero X] in
theorem on_sum (hm : ω ∈ LinearMap.range (sliceForms u π d z) ⊔
    LinearMap.range (sliceForms v π d z)) :
    Closed ω ∧ ∑ g, push (ρ g).toAlgHom ω = 0 := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
  have hd := ha.unit.trans_ne one_ne_zero
  refine ⟨(pull_closed h hd u a.val.val).add (pull_closed h hd v b.val.val),?_⟩
  simp only [map_add,sum_add_distrib]
  exact (congrArg₂ (· + ·) (forms_trace ha.unit hu a)
    (forms_trace ha.unit hv b)).trans (zero_add _)

include hr hn hf

theorem relative_sum :
    Set.InjOn (relative N) (↑(LinearMap.range (sliceForms u π d z) ⊔
      LinearMap.range (sliceForms v π d z)) : Set Ω[X⁄k]) := by
  intro ω hω η hη he
  obtain ⟨ha',hm⟩ := on_sum h ha hu hv (ω:=ω) hω
  obtain ⟨hb',hn'⟩ := on_sum h ha hu hv (ω:=η) hη
  exact relative_inj hr hn ρ hf ha' hb' hm hn' he

theorem relative_difference (w : nt π d) :
    relative N (difference u v z.val (nt π d) w) = 0 ↔
      difference u v z.val (nt π d) w = 0 := by
  constructor
  · intro he
    apply relative_sum h ha hu hv hr hn hf _ (Submodule.zero_mem _) (he.trans (map_zero _).symm)
    let S := LinearMap.range (sliceForms u π d z) ⊔ LinearMap.range (sliceForms v π d z)
    have hu' : sliceForms u π d z w ∈ S := Submodule.mem_sup_left ⟨w,rfl⟩
    have hv' : sliceForms v π d z w ∈ S := Submodule.mem_sup_right ⟨w,rfl⟩
    exact S.sub_mem hu' hv'
  · intro he
    rw [he,map_zero]

end Septic.Monodromy
