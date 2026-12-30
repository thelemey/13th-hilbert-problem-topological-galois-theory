import Septic.CostDirectionPlace

/-! Записка 60. §4. Перестановки, сохраняющие центр и выбранную координату, сохраняют нормирование на поле матрицы. -/
namespace Septic.Cost
open IntermediateField
open scoped Classical IntermediateField
variable {k M I : Type} [Field k] [Field M] [Algebra k M] {x : I → M} {c : I → k} {a : I}

variable {V : ValuationSubring M} {σ : M ≃ₐ[k] M} {p : Equiv.Perm I}

theorem offset_image (hs : ∀ i, σ (x i) = x (p i)) (hp : ∀ i, c (p i) = c i) (i : I) :
    σ (offset x c i) = offset x c (p i) := by
  rw [offset,offset,map_sub,σ.commutes,hs,hp]

theorem direction_stable (hs : ∀ i, σ (x i) = x (p i)) (hp : ∀ i, c (p i) = c i)
    (ha : p a = a) : ∀ b ∈ directions x c a, σ b ∈ directions x c a := by
  change directions x c a ≤ (directions x c a).comap σ.toAlgHom
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  change σ (direction x c a i) ∈ directions x c a
  rw [direction,map_div₀,offset_image hs hp,offset_image hs hp,ha]
  exact direction_mem x c a (p i)

theorem direction_preserves (hi : AlgebraicIndependent k x)
    {j : directions x c a →+* Resid V}
    (hb : ∀ b, Reduces V (algebraMap (directions x c a) M b) (j b))
    (ht : Reduces V (offset x c a) 0)
    (hs : ∀ i, σ (x i) = x (p i)) (hp : ∀ i, c (p i) = c i) (ha : p a = a)
    (u : M) (hu : u ∈ adjoin k (Set.range x)) (h : Reduces V u 0) : Reduces V (σ u) 0 := by
  let B := directions x c a
  let f : B →ₐ[k] B := (σ.toAlgHom.comp B.val).codRestrict B.toSubalgebra
    fun b => direction_stable hs hp ha _ b.property
  let g := σ.toRingEquiv.toRingHom
  have hf (b : B) : Reduces V (g (algebraMap B M b)) ((j.comp f.toRingHom) b) := hb (f b)
  have he : g (offset x c a) = offset x c a := (offset_image hs hp a).trans (by rw [ha])
  have hm : u ∈ B⟮offset x c a⟯ := direction_span hi c a hu
  apply Torus.reduces_zero_iff.mpr
  change V.valuation (g u) < 1
  rw [radial_invariant hb hf ht he hm]
  exact Torus.reduces_zero_iff.mp h

end Septic.Cost
