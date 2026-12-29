module

public import QINilpotent.PaperII.GraphLabel.Compact

/-! Read the graph from a transverse frame. Compact inverse images
are Borel by projecting the closed equation defining the graph. -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {h : E → W} {g : E → S} {k l : ℝ≥0} {x : E} {A : E →L[ℝ] W} {B : E →L[ℝ] S}

def Represents (A : E →L[ℝ] W) (B : E →L[ℝ] S) (D : W →L[ℝ] S) : Prop :=
  ∀ z, B z = D (A z)

noncomputable def read (A : E →L[ℝ] W) (B : E →L[ℝ] S) : W →L[ℝ] S := by
  classical
  exact if t : Function.Bijective A then B.comp
    (LinearEquiv.ofBijective A.toLinearMap t).symm.toLinearMap.toContinuousLinearMap else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ S] in
theorem represents (t : Function.Bijective A) (B : E →L[ℝ] S) :
    Represents A B (read A B) := by
  intro z
  rw [read,dite_eq_left t,ContinuousLinearMap.comp_apply]
  exact congrArg B ((LinearEquiv.ofBijective A.toLinearMap t).symm_apply_apply z).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ S] in
theorem Represents.unique (t : Represents A B D) (p : Function.Bijective A) : read A B = D := by
  ext z
  obtain ⟨y,rfl⟩ := p.2 z
  exact (represents p B y).symm.trans (t y)

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurable (p : finrank ℝ E = finrank ℝ W) (c : IsCompact K) :
    MeasurableSet {z : (E →L[ℝ] W) × (E →L[ℝ] S) | read z.1 z.2 ∈ K} := by
  have t : IsClosed {z : (E →L[ℝ] W) × (E →L[ℝ] S) | ∃ D ∈ K, Represents z.1 z.2 D} := by
    apply compact_exists c
    simp only [Represents,ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq
      ((continuous_snd.comp continuous_fst).clm_apply continuous_const)
      (continuous_snd.clm_apply ((continuous_fst.comp continuous_fst).clm_apply continuous_const))
  have a : MeasurableSet {z : (E →L[ℝ] W) × (E →L[ℝ] S) | Function.Injective z.1} :=
    (ContinuousLinearMap.isOpen_injective.preimage continuous_fst).measurableSet
  have e : {z : (E →L[ℝ] W) × (E →L[ℝ] S) | read z.1 z.2 ∈ K} =
      {z | Function.Injective z.1} ∩ {z | ∃ D ∈ K, Represents z.1 z.2 D} ∪
      {z | Function.Injective z.1}ᶜ ∩ {z | (0 : W →L[ℝ] S) ∈ K} := by
    ext z
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
    by_cases q : Function.Injective z.1
    · have r : Function.Bijective z.1 := ⟨q,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := z.1.toLinearMap) p).mp q⟩
      simp only [q,not_true,false_and,or_false,true_and]
      exact ⟨fun h => ⟨_,h,represents r _⟩,by
        rintro ⟨D,m,n⟩
        rwa [n.unique r]⟩
    simp [q,read,show ¬ Function.Bijective z.1 from fun m => q m.1]
  rw [e]
  exact (a.inter t.measurableSet).union (a.compl.inter (MeasurableSet.const _))

end QINilpotent.PaperII.GraphLabel
