module

public import QINilpotent.PaperII.Separation.Partition

/-! Paper II, red:separate. Pairwise disjoint output blocks and a
spanning family of input blocks suffice. A row without parameters
also has the required splitting. -/
@[expose] public section
namespace QINilpotent.PaperII.Separation
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {y : V} {A : E →ₗ[ℝ] E} {B : Branch H X R}
    {T : Set (Branch H X R)}

theorem partition (h : Equation H μ F s X R g u) (j : Function.Injective X)
    (t : T.Countable) (a : ∀ᵐ x ∂μ, x ∈ s → ∃ b ∈ T, g x = b.P (F x) ∧ u x = b.Q (F x))
    (l : ∀ B ∈ T, Law H μ F (piece s F g B)) : Splits H μ F s X R g u := by
  refine ⟨T,exclusive s F g T,t,?_,?_,?_⟩
  · intro B _ C c n
    exact disjoint_left.mpr fun x m k => m.2 (mem_iUnion₂.mpr ⟨C,⟨c,Ne.symm n⟩,k.1⟩)
  · filter_upwards [a,(ae_ball_iff t).mpr fun b _ => exclusive_ae h j t b] with x q w
    intro m
    obtain ⟨b,hb,d,_⟩ := q m
    exact ⟨b,hb,(w b hb).mp ⟨m,d⟩⟩
  · intro B b
    refine ⟨fun _ m => m.1.1,(l B b).congr ?_ (exclusive_ae h j t B),
      (parameters h j B).mono (fun _ z m => z m.1)⟩
    exact (l B b).measurable.diff
      (MeasurableSet.biUnion (t.mono sdiff_subset) fun C m => (l C m.1).measurable)

theorem Spanning.split (b : Spanning X) (j : Function.Injective X)
    (h : Equation H μ F s X R g u) : Splits H μ F s X R g u := by
  obtain ⟨T,t,a⟩ := red_moment h j b.rank
  exact partition h j t a fun B _ => admissible h b B

theorem no_parameter [Subsingleton Z] (h : Equation H μ F s X R g u) :
    Splits H μ F s X R g u :=
  (trivial X).split (fun _ _ _ => Subsingleton.elim _ _) h

theorem red_separate {ι : Type*} [Nontrivial ι] {P : ι → Submodule ℝ V}
    {Q : ι → Submodule ℝ E} (k : Blocks X P Q) (h : Equation H μ F s X R g u) :
    NoRankOne X ∧ Splits H μ F s X R g u :=
  ⟨k.spanning.rank,k.spanning.split k.injective h⟩

end QINilpotent.PaperII.Separation
