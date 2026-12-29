module

public import QINilpotent.PaperII.Span.LowerEdge

/-! Paper II §5, red:span. In the normalised irreducible
case the highest space generates under the identity component. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}

theorem Family.no_adj (f : Family (fullGroup H.horizontal) Y μ S)
    (n : Normalised H.horizontal vol B) (irr : irreducibleBlocks H.horizontal vol B)
    (t : finrank ℝ (hSpace T μ) = 1) (a b : S)
    (p : Adj e i (summands (fullGroup H.horizontal) S) a b) : False := by
  have : Finite S := f.finite.to_subtype
  have s (j : S) : Graph.Simple (fullGroup H.horizontal)
      (summands (fullGroup H.horizontal) S j) :=
    simple f.toChamber ((f.dimension j.property).trans t)
  exact Graph.no_edges (configuration f.decomp s) n irr p

theorem Family.spanning (f : Family (fullGroup H.horizontal) Y μ S)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B) :
    cyclic (fullGroup H.horizontal) (hSpace T μ) = ⊤ := by
  by_contra pr
  obtain ⟨ν,m,d,Z,r,g⟩ := f.two_peaks (f.different nz n irr pr)
  have k : ν ≠ μ := by rintro rfl; exact d rfl
  obtain ⟨x,hx,nx⟩ := mem_weights.mp f.top.occurs
  obtain ⟨y,hy,ny⟩ := mem_weights.mp (f.occurs m)
  have w := f.commute nz n irr pr m k g hx nx hy ny
  have t := f.line nz n irr pr
  exact f.no_adj n irr t ⟨μ,f.first⟩ ⟨ν,m⟩
    ⟨fun h => k (congrArg Subtype.val h.symm),f.edge f.first m d.symm hx nx hy ny w,
      f.edge m f.first d hy ny hx nx (by rw [ExpChart.ad_skew H.smooth,w,neg_zero])⟩

theorem red_span (p : PolarGroup (fullGroup H.horizontal)) (zero : H.tensor.first = ⊥)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (n : Normalised H.horizontal vol B)
    (irr : irreducibleBlocks H.horizontal vol B)
    (t : Torus (fullGroup H.horizontal) T) (reg : Regular (fullGroup H.horizontal) Y)
    (sep : Separates Y (hWeights T)) (u : TopWeight Y μ) :
    cyclic (fullGroup H.horizontal) (hSpace T μ) = ⊤ := by
  let M := fullGroup H.horizontal
  let S := {ν | Highest M Y ν ∧ hSpace T ν ∈ tops M Y (hSpace T μ)}
  obtain ⟨_,hf,hi⟩ := n.bilip
  have f : Family M Y μ S := ⟨⟨t,closed_full H,p,reg⟩,irr.full H hf hi,u,sep,
    Pairs.red_compact p zero nz n irr,fun _ => Iff.rfl⟩
  exact f.spanning nz n irr

end QINilpotent.PaperII.Span
