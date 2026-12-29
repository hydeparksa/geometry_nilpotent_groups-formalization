module

public import QINilpotent.PaperII.GraphLabel.Kernel

/-! Compact label tests give closed conditions on spanning tuples.
This avoids any choice of Borel representatives for the quotient planes. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLabel
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms

variable {W S : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {d : ℕ} {u : Basis (Fin (d+1)) ℝ W} {i j : Fin (d+1)}
    {D F : W →L[ℝ] S} {X : Submodule ℝ (W →L[ℝ] S)} {K : Set (W →L[ℝ] S)}
    {w z : W} {y : S}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ S] in
theorem compact_exists {Y : Type*} [TopologicalSpace Y] {P : Y → (W →L[ℝ] S) → Prop}
    (c : IsCompact K) (m : IsClosed {z : Y × (W →L[ℝ] S) | P z.1 z.2}) :
    IsClosed {y | ∃ D ∈ K, P y D} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp c
  have r : IsClosed {z : Y × K | P z.1 z.2.val} :=
    m.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have b : {y | ∃ D ∈ K, P y D} = Prod.fst '' {z : Y × K | P z.1 z.2.val} := by
    ext y
    constructor
    · rintro ⟨D,s,t⟩
      exact ⟨(y,⟨D,s⟩),t,rfl⟩
    rintro ⟨⟨y,d⟩,s,rfl⟩
    exact ⟨d.val,d.property,s⟩
  rw [b]
  exact isClosedMap_fst_of_compactSpace _ r

theorem closed (X : Submodule ℝ (W →L[ℝ] S)) (w : W) (c : IsCompact K) :
    IsClosed {v : Fin d → W × S | Matches X w K (Submodule.span ℝ (range v))} := by
  apply compact_exists (c.inter_right X.isClosed_of_finiteDimensional)
  have e (D) (v : Fin d → W × S) :
      Submodule.span ℝ (range v) ≤ (equation X w D).ker ↔
        ∀ j, (v j).2 = reduce X w (D (v j).1) := by
    rw [Submodule.span_le,Set.range_subset_iff]
    exact forall_congr' fun j => equation_zero
  simp_rw [e,ofPred_forall]
  refine isClosed_iInter fun j => isClosed_eq (continuous_snd.comp
    ((continuous_apply j).comp continuous_fst)) ?_
  exact (reduce X w).continuous.comp
    (continuous_snd.clm_apply (continuous_fst.comp ((continuous_apply j).comp continuous_fst)))

noncomputable def test (X : Submodule ℝ (W →L[ℝ] S)) (w : W)
    (K : Set (W →L[ℝ] S)) : Submodule ℝ (W × S) → ℝ :=
  {U | Matches X w K U}.indicator 1

theorem weight [MeasurableSpace W] [BorelSpace W] [MeasurableSpace S] [BorelSpace S]
    (X : Submodule ℝ (W →L[ℝ] S)) (w : W) (c : IsCompact K) (d : ℕ) :
    Weight d (test X w K) := by
  refine ⟨⟨1,fun U => ?_⟩,?_⟩
  · exact (norm_indicator_le_norm_self _ _).trans (by simp)
  exact measurable_const.indicator (closed (d := d) X w c).measurableSet

end QINilpotent.PaperII.GraphLabel
