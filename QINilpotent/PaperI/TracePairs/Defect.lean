module

public import QINilpotent.PaperI.TracePairs.Unmarked

/-! The same product criterion controls the defect of a second increment and the marked quadratic in the potential. -/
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

theorem Sample.right {K : Set (G × G)} (hK : IsCompact K) : Sample σ R K (rhs σ R) := by
  intro l _ h
  have hh := (h _ (hK.image continuous_snd)).comp (D := K) (i := fun _ => Prod.snd)
    (fun _ _ hz => mem_image_of_mem _ hz)
  exact ⟨_,hh.shift R.P (fun n z => σ.act n z.1),fun _ _ _ =>
    shifted_ae R.P (R.row_ae _ _) _⟩

theorem Sample.left {K : Set (G × G)} (hK : IsCompact K) : Sample σ R K (lhs σ R) :=
  fun _ _ h => left_box h hK

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
    [Fintype κ] (v : Basis κ ℝ V)
    {m : κ → U} {w : κ → ℝ}
    (letters : Letters σ e (fun j => i (v j)) w)

include H letters in
theorem pair_defect (k : Marking R e (fun j => i (v j)) m)
    (marks : ∀ j, BoxCost (d-w j) (sample σ (R.row ((T.T x).flip (m j)))))
    (p : T.T x ∈ products σ R d) :
    Returns.DefectCost σ S (R.second x).field d := by
  intro K hK
  refine ((marked_cost H v letters k x marks hK).add
    (((Sample.left hK).pair (Sample.right hK) p).scale (1/2))).cost ?_
  exact fun _ _ _ => second_defect R x _ _

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    [MeasurableSpace L]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem ordered_quadratic (p : ordered T x ∈ products σ R d) (hd : d < u) :
    Paid e ν σ μ u (fun g ω => T.T (R.f g ω) (R.f g ω) x) := by
  let z := R.first.triple R.first (Varies.fixed x) T
  have hh : BoxCost d (sample σ z.field) := by
    intro K hK
    refine ((Sample.on_box hK).pair (Sample.on_box hK) p).cost (fun _ _ _ => z.ae _)
  exact .of_varies z ((hh.weak ν (e := e) (sample_cont σ z.continuous)).strict _ hd).high

end QINilpotent.PaperI.Traces
