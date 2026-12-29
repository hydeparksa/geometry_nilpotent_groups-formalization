module

public import QINilpotent.PaperII.Planes.Length
public import QINilpotent.PaperII.Planes.Determinant

/-! Comparing graph maps for two image planes requires only the
projections onto those planes to be limits of good projections. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}

def available (H : Stratified e D i c) (K : Stratified d D' j c') (f : G → N) :
    Set (E →L[ℝ] V) :=
  {a | ∃ p : Good H K f a.toLinearMap, LocallyLipschitz (p.proj ∘ f)}

def visible (H : Stratified e D i c) (K : Stratified d D' j c') (f : G → N)
    (T : Submodule ℝ E) : Prop :=
  ∃ a ∈ closure (available H K f), Projects a.toLinearMap T

theorem Good.limit (p : Good H K f A) {a : E →L[ℝ] V} (h : a ∈ closure (available H K f))
    (y z : G) : p.jac a.toLinearMap y = p.jac a.toLinearMap z := by
  have t (w : G) : Continuous (fun b : E →L[ℝ] V => p.jac b.toLinearMap w) :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp
      (continuous_const (y := (p.frame w).toContinuousLinearMap)))
  refine closure_minimal ?_ (isClosed_eq (t y) (t z)) h
  rintro b ⟨q,_⟩
  exact (p.jac_eq q y).trans (p.jac_eq q z).symm

theorem Good.injective (p : Good H K f A) (y : G) : Function.Injective (p.frame y) :=
  Function.LeftInverse.injective (p.left y : Function.LeftInverse A (p.frame y))

theorem Good.ext_frame (p : Good H K f A) {y z : G}
    (a : visible H K f (LinearMap.range (p.frame y)))
    (b : visible H K f (LinearMap.range (p.frame z))) : p.frame y = p.frame z := by
  obtain ⟨a,ma,ha⟩ := a
  obtain ⟨b,mb,hb⟩ := b
  have r := ranges ha hb (p.injective y) (p.injective z) (p.limit ma y z) (p.limit mb y z)
  ext w
  have m : p.frame y w ∈ LinearMap.range (p.frame z) := r ▸ LinearMap.mem_range_self _ w
  obtain ⟨v,hv⟩ := m
  have t := congrArg A hv
  rw [p.left,p.left] at t
  exact t ▸ hv.symm

end QINilpotent.PaperII.Planes
