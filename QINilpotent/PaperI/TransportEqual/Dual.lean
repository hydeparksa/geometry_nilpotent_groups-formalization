module

public import QINilpotent.PaperI.TransportMetric.Operator

/-! The positive passive form identifies the quotient with the regular rows. A mark in the radical operates by the transpose of its comparison matrix. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Representatives T E)
    {d : U} (h : Definite T d)

namespace Representatives

noncomputable def read (r : U) : E →ₗ[ℝ] Dual ℝ U where
  toFun x := (T.T (P.s x)).flip r
  map_add' x y := by
    ext z
    simp only [map_add,LinearMap.flip_apply,LinearMap.add_apply]
  map_smul' t x := by
    ext z
    simp only [map_smul,LinearMap.flip_apply,LinearMap.smul_apply,RingHom.id_apply]

theorem read_apply (r : U) (x : E) (y : U) : P.read r x y = T.T (P.s x) y r := rfl

theorem read_regular (red : Reduced T) {r : U} (hr : r ∈ radical T) (x : E) :
    P.read r x ∈ (radical T).dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr fun _ hy => red.lrr _ hy hr

include h in
theorem read_injective : Function.Injective (P.read d) := by
  intro x y he
  exact P.form_injective h (LinearMap.ext fun z => LinearMap.congr_fun he (P.s z))

include h in
theorem read_zero {x : E} (hx : P.read d x = 0) : x = 0 :=
  P.read_injective h (hx.trans (map_zero _).symm)

variable [FiniteDimensional ℝ E]

include h in
theorem read_covers {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator) :
    ∃ x, P.read d x = l := by
  obtain ⟨x,hx⟩ := (P.duality h).surjective (l.comp P.s)
  refine ⟨x,LinearMap.ext fun u => ?_⟩
  have he : T.T (P.s x) (P.s (P.p u)) d = l (P.s (P.p u)) :=
    LinearMap.congr_fun hx (P.p u)
  have hz := (Submodule.mem_dualAnnihilator _).mp hl _ (P.diff u)
  rw [map_sub,sub_eq_zero] at hz
  rw [P.read_apply,P.passive h.1,P.inv,he,← hz]

theorem read_row (red : Reduced T) {r : U} (hr : r ∈ radical T) (x : E) :
    P.read d (P.row h r x) = P.read r x := by
  apply LinearMap.ext
  intro u
  rw [P.read_apply,P.read_apply,P.passive h.1,P.inv,P.full red hr,P.inv]
  exact P.row_apply h r x (P.p u)

end Representatives

end QINilpotent.PaperI.Transport
