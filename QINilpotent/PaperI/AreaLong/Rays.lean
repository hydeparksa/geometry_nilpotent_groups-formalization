module

public import QINilpotent.PaperI.AreaLong.Abstract
public import QINilpotent.PaperI.ExteriorRow.Inside

/-! The rates on the two physical rays control the measured coordinates on the entire free pair. -/
@[expose] public section
namespace QINilpotent.PaperI.Exterior.Long
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι)
    {s a b : ℝ}


variable {D M : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart D M} {J J' : Subgroup D} {N N' : Submodule ℝ M}
    {X W : M} {n : ℕ} (C : CentralFiltration d n)
    (mJ : d.matches J N) (mJ' : d.matches J' N') {w : Dual ℝ U → D → ℝ≥0∞ → ℝ}
    (ins : Inside T J J' w) (raw : ∀ j, PowerOn J (w (A.p j)) 1)
    (hX : X ∈ N') (hW : W ∈ derived d N) (hs : 3 < s) (ha : a = s + 1)

include C mJ mJ' ins raw hX hW hs ha

theorem rays (j : ι ⊕ ι) (k : Bool) :
    ∃ b : ℝ, cond k (2*s) a * b ≤ weight s j ∧
      RayPower d (w (A.coordinates.r j)) (cond k W X) b := by
  have hp : 0 < a := by linarith
  have ht : 0 < 2*s := by linarith
  rcases j with j|j <;> cases k
  · have hh : 1/5 < xcost s / a := by rw [lt_div_iff₀ hp]; unfold xcost; linarith
    exact ⟨xcost s / a,(mul_div_cancel₀ _ hp.ne').le,(ins.passive A j hh).ray mJ' hX (by linarith)⟩
  · have hh : 1/3 < 2 * (xcost s / (2*s)) := by
      have u : 1/6 < xcost s / (2*s) := by rw [lt_div_iff₀ ht]; unfold xcost; linarith
      linarith
    have r := power_derived C mJ hW (show 0 ≤ 2 * (xcost s / (2*s)) by linarith)
      (ins.active A j hh)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at r
    exact ⟨_,(mul_div_cancel₀ _ ht.ne').le,r⟩
  · have hh : 2/3 < pcost s / a := by rw [lt_div_iff₀ hp]; unfold pcost; linarith
    exact ⟨pcost s / a,(mul_div_cancel₀ _ hp.ne').le,(ins.measured A j hh).ray mJ' hX (by linarith)⟩
  refine ⟨1/2,?_,power_derived C mJ hW zero_le_one (raw j)⟩
  change 2*s*(1/2) ≤ pcost s
  unfold pcost
  linarith

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y Z : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B B' : Coefficients Ω U} {σ : DyadicLaw G}
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {y z : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable [IsTopologicalGroup G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis Bool ℝ V) (l : Letters σ e
      (fun j => i (v j)) (fun j => cond j (2*s) a))
    (hY : Equations R e (i (v false)) B) (hZ : Equations R e (i (v true)) B')

include H l in
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem measured {π : G →* D}
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • cond j W X))
    (rows : ∀ b g p, size p (R.row b g) = w b (π g) p) :
    Loops.Measured σ R A.coordinates (weight s) := by
  intro j
  apply box_of_rays H v l R.P (R.row_add _) (R.regular _)
  intro k
  obtain ⟨b,hb,r⟩ := rays A C mJ mJ' ins raw hX hW hs ha j k
  refine ⟨b,hb,?_⟩
  simpa only [RayPower,rows,phys] using r

end QINilpotent.PaperI.Exterior.Long
