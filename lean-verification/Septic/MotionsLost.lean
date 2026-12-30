import Septic.AlgebraicTransport
import Septic.MotionsVelocities
import Mathlib.SetTheory.Cardinal.ToNat

/-! Записка 61. §3. Точная размерность пространства направлений, сохраняющих произвольный набор функций. -/
namespace Septic.Motions
open IntermediateField Module Cardinal
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {ι : Type} {y : ι → M}
    {m r : ℕ} {a : Fin m → M}

noncomputable def rank (k : Type) [Field k] [Algebra k M] (y : ι → M) : ℕ :=
  (Algebra.trdeg k (adjoin k (Set.range y))).toNat

theorem basis_in_field {B : IntermediateField k M} (h : Algebra.trdeg k B < ℵ₀) :
    ∃ b : Fin (Algebra.trdeg k B).toNat → B, IsTranscendenceBasis k b := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis k B
  have he : #(Fin (Algebra.trdeg k B).toNat) = #s := by
    rw [hb.cardinalMk_eq_trdeg,mk_fin,cast_toNat_of_lt_aleph0 h]
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp he.le
  exact ⟨_,(hb.1.comp i i.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    (by rw [he,hb.cardinalMk_eq_trdeg])⟩

theorem kernel_of_basis [CharZero M] {b : Fin r → adjoin k (Set.range y)}
    (hb : IsTranscendenceBasis k b) :
    LinearMap.ker (velocities k y) =
      LinearMap.ker (velocities k ((adjoin k (Set.range y)).val ∘ b)) := by
  let B := adjoin k (Set.range y)
  let v := B.val ∘ b
  ext D
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro hd
    have hh : ∀ z ∈ B, D z = 0 := zero_on_generated D
      (by rintro _ ⟨i,rfl⟩;exact congrFun hd i)
    exact funext fun i => hh _ (b i).property
  intro hd
  let T := adjoin k (Set.range v)
  have hh : ∀ z ∈ T, D z = 0 := zero_on_generated D
    (by rintro _ ⟨i,rfl⟩;exact congrFun hd i)
  have ha (x : B) : IsAlgebraic T x.val := by
    letI := hb.isAlgebraic_field
    refine transport_adjoin (F:=T) B.val.toRingHom ?_ ?_
      (Algebra.IsAlgebraic.isAlgebraic (R:=adjoin k (Set.range b)) x)
    · intro a
      exact algebraic_mem_of (T.algebraMap_mem a)
    rintro _ ⟨i,rfl⟩
    exact algebraic_mem_of (show v i ∈ T from subset_adjoin k _ (Set.mem_range_self i))
  exact funext fun i => zero_on_algebraic (overConstants D T hh)
    (ha ⟨y i,subset_adjoin k _ (Set.mem_range_self i)⟩)

theorem lost [CharZero M] (h : IsTranscendenceBasis k a) (y : ι → M) :
    rank k y + finrank M (LinearMap.ker (velocities k y)) = m := by
  obtain ⟨hf,he⟩ := direction_dimension h
  let B := adjoin k (Set.range y)
  have ht := trdeg_le_of_injective B.val B.val.injective
  rw [← h.cardinalMk_eq_trdeg,mk_fin] at ht
  obtain ⟨b,hb⟩ := basis_in_field (ht.trans_lt (nat_lt_aleph0 _))
  have hs := velocities_surj (hb.1.map' B.val.injective)
  have hr := (velocities k (B.val ∘ b)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_fin,he] at hr
  rw [kernel_of_basis hb]
  exact hr

end Septic.Motions
