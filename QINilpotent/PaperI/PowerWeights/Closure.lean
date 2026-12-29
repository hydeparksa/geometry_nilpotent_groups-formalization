module

public import QINilpotent.PaperI.PowerWeights.Joint

/-! Closing the scaled system. Only the horizontal unknowns need an initial estimate. The central potential is recovered at each shift by the fixed character test. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)
variable {x : ι → U} {w : ι → ℚ}
variable (b : Basis τ ℝ Z) [Fintype κ]
open Estimates.Perturb
variable {G L V Ω : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis ι ℝ V) {μ : Measure Ω}
    [MeasurableSpace L] (ν : Measure L) (θ : ℝ)
    (u : Dual ℝ U →ₗ[ℝ] Estimates.Family e μ) (z : τ → Estimates.Family e μ)
variable [Finite ι] [Finite τ] [BorelSpace L] [IsAddHaarMeasure ν] [FiniteDimensional ℝ L]
    {θ u f H v ν b z}
    (h : Marks f x w)
include h

theorem Marks.close (hθ : 0 < θ) (joint : Joint b H v ν θ u z t x w)
    (half : Halves f H v ν u w)
    (start : ∀ n, ∃ d, High (Square μ) ν (atHeight d (u (reading f n)))) :
    ∀ n, High (Square μ) ν (atHeight (cost θ (f.w n)) (u (reading f n))) := by
  let y := normalisedRows f θ u z
  let B := ι × ι × τ
  let rows (p : B) := principalSystem f b H v x y (Test.second (w := w) p.1 p.2.1 p.2.2)
  let s (p : B) := lowerSet f w p.1 p.2.1
  let d (p : B) (n : κ) := Powers.gap θ (w p.1) (w p.2.1) (f.w n)
  let err (p : B) (n : κ) :=
    slot t x (b.coord p.2.2) p.1 p.2.1 (f.e n) • y (.inl n)
  refine perturb_scaled (f := fun n => y (.inl n)) (ν := ν) (E := rows)
    (s := s) (δ := d) (R := err) ?_ ?_ ?_ ?_ ?_
  · intro r hr eq n
    exact h.solve_shift b z (θ := θ) half r hr (fun j k c => eq (j,k,c)) (.inl n)
  · intro p n _ r hi
    unfold err
    rw [atHeight_smul]
    exact (hi n).smul (squareCosts μ) _
  · refine Perturb.gap fun p n hn => gap_pos hθ ?_
    exact (Finset.mem_filter.mp hn).2
  · rintro ⟨j,k,c⟩
    have q := joint j k c
    rw [h.read_split θ u z,← add_assoc] at q
    exact q
  · refine Perturb.common fun n => ?_
    obtain ⟨r,hr⟩ := start n
    refine ⟨r - cost θ (f.w n),?_⟩
    change High (Square μ) ν (atHeight _ (atHeight (cost θ (f.w n)) (u (reading f n))))
    rwa [atHeight_comp,sub_add_cancel]

end QINilpotent.PaperI.Powers
