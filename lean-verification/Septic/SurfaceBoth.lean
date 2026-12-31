import Septic.SurfaceSparse

/-! Записка 23, лемма 3. Для одной и той же семёрки различных
корней T⁷+T²+1 проверяем условие на линейные комбинации в обеих
системах 15 и 14b. -/
namespace Septic.SurfaceRoots
open Lean.Grind SurfaceCubics SurfaceIsotropic
variable {F : Type} [Field F] {x y z : Seven → F} {a b c u v : F}

theorem injective_get {I : Type} (s : List I) (h : s.Nodup)
    (i j : Fin s.length) (he : s.get i = s.get j) : i = j := by
  induction s with
  | nil => exact Fin.elim0 i
  | cons a s ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change a = s.get j at he
        exact False.elim (hn (he.symm ▸ List.get_mem s j))
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change s.get i = a at he
        exact False.elim (hn (he ▸ List.get_mem s i))
      | succ j => exact congrArg Fin.succ (ih hs i j he)

theorem centered_roots (h : ∀ i, sparse a b c (x i) = 0)
    (hi : ∀ i j, x i = x j → i = j) : Centered x := by
  intro i j k l m n p hd
  let s := [i,j,k,l,m,n,p]
  let X : Fin 7 → F := fun r => x (s.get r)
  have he (r t) (hx : X r = X t) : r = t :=
    injective_get s hd r t (hi _ _ hx)
  obtain ⟨h₁,h₂,h₃,_⟩ := sparse_sums (x := X) (fun r => h (s.get r)) he
  exact ⟨h₁,h₂,h₃⟩

def SparseSimple (a b c : F) :=
  ∀ r, numerator (sparseJet a b c r) = 0 → derivative (sparseJet a b c r) ≠ 0

theorem sparse_no_line (h : ∀ i, sparse a b c (x i) = 0)
    (hi : ∀ i j, x i = x j → i = j) (hn : ∀ i, x i ≠ 0)
    (h2 : (2:F) ≠ 0) (h7 : (7:F) ≠ 0) (hc : (-49*28:F) ≠ 0)
    (hs : SparseSimple a b c) (hy : Centered y) (hj : ∀ i j, y i = y j → i = j)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : Mixed x y z u v) :
    ∃ m : F, m ≠ 0 ∧ ∀ i, y i = m*x i := by
  have hx := centered_roots h hi
  rcases normal hi hj (four_eq h2 hc hx hy hn hi hj hu hv he) with
    ⟨m,n,ha⟩|⟨r,s,w,hw,ha⟩
  · exact ⟨m,affine_scale h7 hx hy hj ha⟩
  have ht := jet_at_pole h hi (fun i => y i-s) r w ha
  obtain ⟨hp,hq,hr⟩ := translated hy s
  rw [hp,hq,hr] at ht
  obtain ⟨hm,hd⟩ := multiple hw ht
  exact False.elim (hs r hm hd)

theorem sample_simple (h0 : (105404756927015910 : F) ≠ 0) :
    SparseSimple (1:F) 0 1 := by
  intro r hm hn
  have hv : num r 1 0 1 = 0 := by
    simp only [numerator,sparseJet,sparse] at hm
    unfold num
    grind
  have hd : -980*r^6-1470*r^4+20*r = 0 := by
    simp only [derivative,sparseJet,sparse] at hn
    clear hm hv
    grind
  have he := mobius r
  rw [hv,hd] at he
  exact h0 (by rw [← he]; grind)

theorem both (h : ∀ i, (x i)^7+(x i)^2+1 = 0)
    (hi : ∀ i j, x i = x j → i = j)
    (hc : Constants F) (h2 : (2:F) ≠ 0) (hn : (-49*28:F) ≠ 0)
    (h0 : (105404756927015910:F) ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (∀ y z, iso y (sq y) → iso z (sq z) → regular y → centered y →
      (∀ i j, entry z i j = u*entry x i j + v*entry y i j) →
      ∃ m : F, m ≠ 0 ∧ ∀ i, y i = m*x i) ∧
    (∀ y z, Centered y → (∀ i j, y i = y j → i = j) → Mixed x y z u v →
      ∃ m : F, m ≠ 0 ∧ ∀ i, y i = m*x i) := by
  refine ⟨fun _ _ => septic_no_line hu hv h2 h hi hc,?_⟩
  have hh (i) : sparse 1 0 1 (x i) = 0 := by unfold sparse; have := h i; grind
  have hx (i) : x i ≠ 0 := by
    intro he
    have hg := h i
    rw [he] at hg
    have h₁ : (1:F) = 0 := by grind
    exact h2 (by rw [show (2:F) = 1+1 by grind,h₁]; grind)
  exact fun _ _ hy hj => sparse_no_line hh hi hx h2 hc.seven hn (sample_simple h0) hy hj hu hv

end Septic.SurfaceRoots
