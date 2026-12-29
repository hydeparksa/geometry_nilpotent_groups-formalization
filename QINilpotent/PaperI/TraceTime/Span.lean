module

public import QINilpotent.PaperI.TraceTime.Choice

/-! All the rows seen by the tensor are spanned by readings with a basis vector on the left. The same power extends to their span on a single arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}


def readers (f : Flag.Frame T ι) : Set (Dual ℝ U) :=
  {l | ∃ i : ι, ∃ y, l = (T.T (f.e i)).flip y}

theorem readers_span [FiniteDimensional ℝ U] (f : Flag.Frame T ι) :
    T.common.dualAnnihilator ≤ Submodule.span ℝ (readers f) := by
  let V := Submodule.span ℝ (readers f)
  suffices hh : V.dualCoannihilator ≤ T.common by
    change _ ≤ V
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := V)]
    exact fun _ hl => (Submodule.mem_dualAnnihilator _).mpr fun _ hx =>
      (Submodule.mem_dualAnnihilator _).mp hl _ (hh hx)
  intro x hx y z
  rw [T.skew]
  suffices h : (T.T.flip x).flip z = 0 by rw [show T.T y x z = 0 from DFunLike.congr_fun h y,neg_zero]
  refine f.e.ext fun i => ?_
  exact (Submodule.mem_dualCoannihilator _).mp hx _ (Submodule.subset_span
    (show (T.T (f.e i)).flip z ∈ readers f from ⟨i,z,rfl⟩))

theorem ray_span {K : Set (Dual ℝ U)} (hZ : Z ∈ E.N)
    (h : ∀ l ∈ K, RayPower e (costs E.u l) Z r) (hl : l ∈ Submodule.span ℝ K) :
    RayPower e (costs E.u l) Z r := by
  have he (t : ℝ) : e.exp (t • Z) ∈ E.D := (E.inner _).mpr (E.N.smul_mem t hZ)
  induction hl using Submodule.span_induction with
  | mem l hl => exact h l hl
  | zero =>
    refine ⟨_,Allowance.const 0 le_rfl,fun _ _ t _ p hp ht => ?_⟩
    rw [E.rows.zero _ (he t) _ hp ht,zero_mul]
  | add x y _ _ hx hy =>
    obtain ⟨K,hK,b⟩ := hx
    obtain ⟨M,hM,c⟩ := hy
    refine ⟨_,hK.add hM,fun R hR t ht p hp he' => ?_⟩
    rw [add_mul]
    exact (E.rows.add _ _ _ (he t) _ hp he').trans
      (add_le_add (b _ hR _ ht _ hp he') (c _ hR _ ht _ hp he'))
  | smul a x _ hx =>
    obtain ⟨K,hK,b⟩ := hx
    refine ⟨_,hK.scale (abs_nonneg a),fun R hR t ht p hp he' => ?_⟩
    rw [E.rows.smul _ _ _ (he t) _ hp he',mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ hR _ ht _ hp he') (abs_nonneg a)

end Source

end QINilpotent.PaperI.Traces
