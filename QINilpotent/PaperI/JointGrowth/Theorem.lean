module

public import QINilpotent.PaperI.JointGrowth.Tuple
public import QINilpotent.PaperI.CommutatorPower.Scalar
public import QINilpotent.PaperI.CutIntegral.Increment

/-! Paper I, th:third. On any compact word ball, signed return windows for each row imply the summable one-third estimate for the entire tuple. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} (P : Spatial S) (strong : S.Strong)

def Windows (e : ExpChart G L) (S : Action G (Hilbert μ)) (α : L →ₗ[ℝ] Hilbert μ) :=
  ∀ X : L, ∃ u d : ℕ → Hilbert μ, ReturnWindow e S X 3 1 (α X) u d

theorem Windows.moments (h : Windows e S α) (X : L) : PolyMoments μ (α X) := by
  obtain ⟨_,_,a⟩ := h X
  exact a.velocity

include P strong in
theorem Windows.all [IsProbabilityMeasure μ] (h : Windows e S α) (g : G) : All (Scalar.integral e S α g) :=
  integral_all P strong (fun a => (h.moments a).all) g

variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c)

include P strong C

theorem Windows.growth (h : Windows e S α) (closed : Scalar.Closed S e α) :
    Growth (fun g p => size p (Scalar.integral e S α g)) := by
  obtain ⟨Q⟩ := split_exists C
  have l := scalar_length P strong h.moments (Scalar.cocycle C strong closed) ⊤
  apply word_growth Q l
  intro X
  obtain ⟨u,d,hd⟩ := h X
  exact ray_of_window P strong hd

variable {ι : Type*} [Fintype ι] {β : ι → L →ₗ[ℝ] Hilbert μ}
    (h : ∀ i, Windows e S (β i)) (closed : ∀ i, Scalar.Closed S e (β i))

include h closed

theorem tuple_bound : Growth (moment (fun i => Scalar.integral e S (β i))) :=
  tuple_growth (fun i => (h i).all P strong) fun i => (h i).growth P strong C (closed i)

theorem th_third {B : Set G} (hB : IsCompact B) :
    let w := moment (fun i => Scalar.integral e S (β i))
    (∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      Summable (fun n => normalised B w n p ^ p.toReal) ∧
      (∑' n, normalised B w n p ^ p.toReal) ^ p.toReal⁻¹ ≤ K p) ∧
    ∀ p : ℝ≥0∞, p ≠ ∞ → Little B (fun g => w g p) := by
  have hg := tuple_bound P strong C h closed
  exact ⟨hg.series (fun _ _ => lpNorm_nonneg) hB,
    fun _ ht => tuple_little (fun i => (h i).all P strong) hg hB ht⟩

end QINilpotent.PaperI.OneThird
