import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записка 47. Сведение открытых условий к одной точке
ультрастепени. Замкнутость поля получаем, поднимая многочлен
в прямое произведение и выбирая корни покоординатно. -/
namespace Septic
open Filter
variable {ι M : Type} [Field M] {U : Ultrafilter ι}
open Polynomial

abbrev Ultra (U : Ultrafilter ι) (M : Type) := Germ (U : Filter ι) M

def germMap (U : Ultrafilter ι) (M : Type) [Field M] : (ι → M) →+* Ultra U M :=
  Germ.coeRingHom _

theorem germ_surjective (U : Ultrafilter ι) (M : Type) [Field M] :
    Function.Surjective (germMap U M) := fun x => Germ.inductionOn x (fun y => ⟨y,rfl⟩)

theorem large_eq (f g : ι → M) :
    germMap U M f = germMap U M g ↔ ∀ᶠ i in (U : Filter ι), f i = g i := Germ.coe_eq

theorem large_ne (f g : ι → M) :
    germMap U M f ≠ germMap U M g ↔ ∀ᶠ i in (U : Filter ι), f i ≠ g i := by
  rw [Ne,large_eq]
  exact ⟨fun h => (U.em fun i => f i = g i).resolve_left h,fun hh he =>
    (hh.and he).exists.elim fun _ h => h.1 h.2⟩

theorem germ_nonzero {f : ι → M} :
    germMap U M f ≠ 0 ↔ ∀ᶠ i in (U : Filter ι), f i ≠ 0 := large_ne f 0

theorem ultra_closed (U : Ultrafilter ι) (M : Type) [Field M] [IsAlgClosed M] :
    IsAlgClosed (Ultra U M) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  let φ := germMap U M
  obtain ⟨q,hq⟩ := Polynomial.map_surjective φ (germ_surjective U M) p
  let n := p.natDegree
  have hn : 0 < n := hi.natDegree_pos
  have hc : φ (q.coeff n) ≠ 0 := by
    rw [← coeff_map,hq]
    exact leadingCoeff_ne_zero.mpr hp.ne_zero
  have hr (i : ι) : ∃ a : M, q.coeff n i ≠ 0 →
      eval a (q.map (Pi.evalRingHom (fun _ : ι => M) i)) = 0 := by
    by_cases h : q.coeff n i = 0
    · exact ⟨0,fun h' => (h' h).elim⟩
    let ψ := Pi.evalRingHom (fun _ : ι => M) i
    have hh : (q.map ψ).coeff n ≠ 0 := by rw [coeff_map]; exact h
    have he := hn.trans_le (le_natDegree_of_ne_zero hh)
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (q.map ψ) (ne_of_gt (natDegree_pos_iff_degree_pos.mp he))
    exact ⟨a,fun _ => ha⟩
  choose r hr using hr
  refine ⟨φ r,?_⟩
  rw [← hq,eval_map,eval₂_at_apply]
  apply (large_eq _ (0 : ι → M)).mpr
  filter_upwards [germ_nonzero.mp hc] with i hi'
  have he := hr i hi'
  rw [eval_map] at he
  exact (eval₂_at_apply (Pi.evalRingHom (fun _ : ι => M) i) r).symm.trans he

end Septic
