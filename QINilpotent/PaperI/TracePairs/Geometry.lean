module

public import QINilpotent.PaperI.TransportPairs.Split
public import QINilpotent.PaperI.LoopStrict.Theorem

/-! Paper I §11. Projecting only the undifferentiated input avoids a regular correction on the fresh mixed row. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
open Transport
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}

noncomputable def ordered (T : Triple U ℝ) (i : U) : U →ₗ[ℝ] Dual ℝ U :=
  T.T.compr₂ (LinearMap.applyₗ i)

theorem ordered_apply (T : Triple U ℝ) (i x y : U) : ordered T i x y = T.T x y i := rfl

theorem outer_identity (T : Triple U ℝ) (x y : U) :
    (T.T.flip x).flip y = (T.T x).flip y - (T.T y).flip x := by
  apply LinearMap.ext
  intro z
  change T.T z x y = T.T x z y - T.T y z x
  have hh := T.cyclic z x y
  rw [T.skew x y z] at hh
  linarith

theorem outer_le : outer T B ≤ third T B ⊔ second T B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,hy,rfl⟩
  rw [outer_identity]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (third_row T B _ hy))
    (Submodule.mem_sup_right (second_row T B hy _))

theorem common_outer : outer T B ≤ T.common.dualAnnihilator := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,_,rfl⟩
  exact (Submodule.mem_dualAnnihilator _).mpr fun _ hz =>
    T.mem_first.mp (T.common_le_first hz) x y

theorem common_middle (T : Triple U ℝ) (x y : U) :
    (T.T x).flip y ∈ T.common.dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr fun _ hz => T.middle_zero hz x y

theorem common_third : third T B ≤ T.common.dualAnnihilator := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,_,rfl⟩
  exact common_middle T x y

theorem common_second : second T B ≤ T.common.dualAnnihilator := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,_,y,rfl⟩
  exact common_middle T x y

variable [FiniteDimensional ℝ U]

theorem one_sided (le : radical T ≤ B) (hx : x ∈ B)
    (inner : Pairs C (outer T B ⊔ (radical T).dualAnnihilator) (mixed T B))
    (strip : Pairs C (radical T).dualAnnihilator (third T B)) :
    ordered T x ∈ C := by
  have eq : ordered T x = (ordered T x).comp (inward B) + (ordered T x).comp (outside B) := by
    ext y z
    change T.T y z x = T.T (y - outside B y) z x + T.T (outside B y) z x
    simp only [map_sub,LinearMap.sub_apply,sub_add_cancel]
  rw [eq]
  refine C.add_mem (inner.factor ?_ ?_) (strip.factor ?_ ?_)
  · intro y
    exact on_adjusted le (outer_row T B y hx)
  · intro y
    exact mixed_row T B (inward_mem B y) hx
  · intro y
    exact off_regular le ((T.T.flip y).flip x)
  intro y
  exact third_row T B _ hx

end QINilpotent.PaperI.Traces
