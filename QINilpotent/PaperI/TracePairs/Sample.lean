module

public import QINilpotent.PaperI.TracePairs.Spaces

/-! Transport row bounds to incoming, fresh and translated families of first coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable {E : Type*} {K : Set E} {f g h : ℕ → E → Ω → U} {F : U →ₗ[ℝ] Dual ℝ U}

def Sample (σ : DyadicLaw G) (R : Powers.Potential S T) (K : Set E) (f : ℕ → E → Ω → U) :=
  ∀ l s, BoxCost s (sample σ (R.row l)) → ScalarCost μ K s (fun n z ω => l (f n z ω))

namespace Sample
theorem pair (hf : Sample σ R K f) (hg : Sample σ R K g) (h : F ∈ products σ R d) :
    ScalarCost μ K d (fun n z ω => F (f n z ω) (g n z ω)) := by
  induction h using Submodule.span_induction with
  | mem F h =>
    obtain ⟨l,k,a,b,rfl,hl,hk,hd⟩ := h
    exact ((hf _ _ hl).mul (hg _ _ hk)).raise hd
  | zero => exact .zero
  | add _ _ _ _ hi hj => exact hi.add hj
  | smul a _ _ hi => exact hi.scale a

theorem on_box {B : Set G} (hB : IsCompact B) :
    Sample σ R B (fun n z => R.f (σ.act n z)) :=
  fun l _ h => ⟨_,h B hB,fun _ _ _ => R.row_ae l _⟩

theorem incoming {B : Set G} (hB : IsCompact B) :
    Sample σ R (B ×ˢ Icc (0:ℝ) 1) (past σ R) :=
  fun l _ h => ⟨_,(h B hB).incoming,fun _ _ _ => R.row_ae l _⟩

theorem fresh (I : Letter e σ S Z a) (B : Set G) :
    Sample σ R (B ×ˢ Icc (0:ℝ) 1) (Loops.next σ R e Z a) := by
  intro l _ h
  let path (t : ℝ) := e.exp (t • Z)
  have hc : Continuous path := e.exp.continuous.comp (continuous_id.smul continuous_const)
  have hK := h _ (isCompact_Icc.image hc : IsCompact (path '' Icc 0 1))
  have J := hK.comp (D := B ×ˢ Icc (0:ℝ) 1) (i := fun _ z => path z.2)
    (fun _ _ hz => mem_image_of_mem path hz.2)
  refine ⟨_,J.shift R.P (fun n z => σ.act n z.1),fun n z _ => ?_⟩
  rw [sample,show path z.2 = _ from rfl,I.dilation]
  exact shifted_ae R.P (R.row_ae _ _) _
end Sample

end QINilpotent.PaperI.Traces
