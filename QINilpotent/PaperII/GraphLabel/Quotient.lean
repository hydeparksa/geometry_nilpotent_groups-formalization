module

public import QINilpotent.PaperII.GraphLabel.Read

/-! Apply the two quotient maps to a transverse frame. The result
has rank at most d and its image detects every compact label test. -/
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

noncomputable def project (X : Submodule ℝ (W →L[ℝ] S)) (u : Basis (Fin (d+1)) ℝ W) (i : Fin (d+1))
    (A : E →L[ℝ] W) (B : E →L[ℝ] S) : E →L[ℝ] W × S :=
  ((drop u i).comp A).prod ((reduce X (u i)).comp B)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quotient (t : Represents A B D) (p : Function.Surjective A)
    (m : D ∈ X) (k : Kernel X (u i)) :
    Matches X (u i) K (project X u i A B).toLinearMap.range ↔ D ∈ K := by
  constructor
  · rintro ⟨F,⟨b,n⟩,s⟩
    suffices D = F from this.symm ▸ b
    apply k.unique m n
    intro w
    obtain ⟨z,rfl⟩ := p w
    have e := equation_zero.mp (show equation X (u i) F (project X u i A B z) = 0 from
      s ⟨z,rfl⟩)
    change reduce X (u i) (B z) = reduce X (u i) (F (drop u i (A z))) at e
    rwa [t z,reduce_drop n] at e
  intro b
  refine ⟨D,⟨b,m⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  apply equation_zero.mpr
  change reduce X (u i) (B z) = reduce X (u i) (D (drop u i (A z)))
  rw [reduce_drop m,t z]

omit [MeasurableSpace E] [BorelSpace E] in
theorem rank (t : Represents A B D) (p : Function.Surjective A) (m : D ∈ X)
    (u : Basis (Fin (d+1)) ℝ W) (i) (n : finrank ℝ E = d+1) :
    finrank ℝ (project X u i A B).toLinearMap.range ≤ d := by
  obtain ⟨z,r⟩ := p (u i)
  have a : z ≠ 0 := by
    rintro rfl
    exact u.ne_zero i (r.symm.trans (map_zero A))
  have b : project X u i A B z = 0 := by
    simp only [project,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,t z,r,
      drop_self,reduce_at m]
    rfl
  have l : finrank ℝ (project X u i A B).toLinearMap.ker ≠ 0 := by
    intro h
    exact a (show z ∈ (⊥ : Submodule ℝ E) from
      (Submodule.finrank_eq_zero.mp h) ▸
        (show z ∈ (project X u i A B).toLinearMap.ker from b))
  have y := LinearMap.finrank_range_add_finrank_ker (project X u i A B).toLinearMap
  omega

end QINilpotent.PaperII.GraphLabel
