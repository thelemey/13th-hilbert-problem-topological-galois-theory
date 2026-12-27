import Septic.DiagramBlockMatch

/-! Записка 47. Семь уравнений над кольцом нормирования струй
дают одни и те же решения в общем и специальном слоях. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}
    {u v : Seven M} {U W : Seven (Tangent F)}

def FormMatch (V : ValuationSubring M) (j : F →+* Resid V)
    (d : Fin 3 → Derivation k M M) (A : Form M) (B : Form (Tangent F)) : Prop :=
  ∀ i l, JetMatch V j d (A i l) (B i l)

theorem Fits.map_unique {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {r s : Seven A} {a b : A} {L : Form A} (h : Fits r s a b L)
    {t w : Seven B} {c e : B} {N : Form B} (g : Fits t w c e N)
    (hu : IsUnit (inputBlock r s).det) {f : A →+* C} {l : B →+* C}
    (hr : f ∘ r = l ∘ t) (hs : f ∘ s = l ∘ w) (ha : f a = l c) (hb : f b = l e) :
    mapForm f L = mapForm l N := by
  have hg := h.map f
  have hi := mapped_block_unit hu f
  rw [hr,hs,ha,hb] at hg
  rw [hr,hs] at hi
  exact hg.unique (g.map l) hi

theorem fits_match (hu : ∀ i, JetMatch V j d (u i) (U i))
    (hv : ∀ i, JetMatch V j d (v i) (W i))
    (h : (inputBlock U W).det.fst ≠ 0)
    (hx : JetMatch V j d x X') (hy : JetMatch V j d y Y')
    {B : Form (Tangent F)} (hb : Fits U W X' Y' B) :
    ∃ A : Form M, Fits u v x y A ∧ FormMatch V j d A B := by
  obtain ⟨A,ha⟩ := fits_of_unit (isUnit_iff_ne_zero.mpr ((input_match hu hv).ne_zero h)) x y
  obtain ⟨r,hr,hr'⟩ := matched_seven hu
  obtain ⟨s,hs,hs'⟩ := matched_seven hv
  obtain ⟨a,ha₁,ha₂⟩ := hx
  obtain ⟨b,hb₁,hb₂⟩ := hy
  have hh := block_unit hr' hs' h
  obtain ⟨L,hl⟩ := fits_of_unit hh a b
  have he : mapForm (jetMap V.subtype) L = mapForm (recordJet d) A :=
    hl.map_unique ha hh hr hs ha₁ hb₁
  have he' : mapForm (jetMap (IsLocalRing.residue V)) L = mapForm (jetMap j) B :=
    hl.map_unique hb hh hr' hs' ha₂ hb₂
  exact ⟨A,ha,fun i l => ⟨L i l,congrFun (congrFun he i) l,congrFun (congrFun he' i) l⟩⟩

theorem fits_match_of_inverse (hu : ∀ i, JetMatch V j d (u i) (U i))
    (hv : ∀ i, JetMatch V j d (v i) (W i)) {N : Matrix (Fin 7) (Fin 7) F}
    (hn : N * inputBlock (scalarPart F ∘ U) (scalarPart F ∘ W) = 1)
    (hx : JetMatch V j d x X') (hy : JetMatch V j d y Y')
    {B : Form (Tangent F)} (hb : Fits U W X' Y' B) :
    (inputBlock u v).det ≠ 0 ∧ ∃ A : Form M, Fits u v x y A ∧ FormMatch V j d A B := by
  have hh : (inputBlock U W).det.fst ≠ 0 := by
    change scalarPart F (inputBlock U W).det ≠ 0
    rw [input_det_map]
    exact Matrix.det_ne_zero_of_left_inverse hn
  exact ⟨(input_match hu hv).ne_zero hh,fits_match hu hv hh hx hy hb⟩

end Septic.Diagram
