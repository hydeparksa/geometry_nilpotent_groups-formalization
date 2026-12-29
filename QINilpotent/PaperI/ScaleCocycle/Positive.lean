module

public import QINilpotent.PaperI.ScaleCocycle.Measurable

/-! Steinhaus supplies a neighbourhood of short differences with two bounded endpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Pointwise



theorem difference_bound {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (u : G → ℝ)
    (hu : let _ := borel G; Measurable u) :
    ∃ R : ℝ, ∀ᶠ h in 𝓝 (1 : G), ∃ g, u g ≤ R ∧ u (g*h) ≤ R := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  let B (n : ℕ) := {g : G | u g⁻¹ ≤ n}
  have me (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_le ((show Measurable u from hu).comp measurable_inv) measurable_const
  have pos : ∃ n, 0 < (haar : Measure G) (B n) := by
    by_contra! h
    have hh := measure_iUnion_null (μ := (haar : Measure G)) (fun n => nonpos_iff_eq_zero.mp (h n))
    have top : (⋃ n, B n) = univ := by
      exact eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge (u x⁻¹))
    rw [top] at hh
    exact (measure_univ_pos.mpr (NeZero.ne (haar : Measure G))).ne' hh
  obtain ⟨n,hn⟩ := pos
  refine ⟨n,?_⟩
  filter_upwards [div_mem_nhds_one_of_haar_pos haar (B n) (me n) hn] with h hh
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_div.mp hh
  exact ⟨a⁻¹,ha,by rw [div_eq_mul_inv,inv_mul_cancel_left]; exact hb⟩

end QINilpotent.PaperI.Scaling
