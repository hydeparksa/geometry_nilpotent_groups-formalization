module

public import QINilpotent.PaperII.RowLeaves.Common
public import QINilpotent.PaperII.Loss.Conclusion

/-! Paper II, red:rows. In the normalisation of red:minimal the
common-plane conclusion alone contradicts irreducibility. Thus one
non-trivial lowering row has to fail the splitting criterion. -/
@[expose] public section
namespace QINilpotent.PaperII.RowLeaves
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic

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
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0} {g h : G} {z : H.horizontal.H E}
    {a : V →ₗ[ℝ] V} {f : G → G}

theorem proper (c : Chamber M Y) (u : Highest M Y μ) (irr : Adapted.Irreducible M)
    (nc : derived (alg M) ⊓ symmetric V ≠ ⊥) : hSpace T μ ≠ ⊤ := by
  obtain ⟨α,p⟩ := c.active_nonempty u irr nc
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp p.1.2
  obtain ⟨x,m,k⟩ := mem_weights.mp u.occurs
  intro t
  have b : X x ∈ hSpace T μ := by rw [t]; exact Submodule.mem_top
  have e := weight_unique (root_shift h m) b (c.move u p h n m k)
  have z : α = 0 := neg_eq_zero.mp (add_eq_left.mp e)
  exact p.1.1.ne (by rw [z,LinearMap.zero_apply])

theorem red_rows (n : Normalised H.horizontal vol B) (irr : irreducibleBlocks H.horizontal vol B)
    (nc : derived (alg (fullGroup H.horizontal)) ⊓ symmetric V ≠ ⊥)
    (p : Generated (fullGroup H.horizontal) Y μ) (u : TopWeight Y μ) (s : Separates Y (hWeights T)) :
    let d := Loss.full p.toChamber u s
    ∃ a : d.indices, d.part a.val ≠ ⊥ ∧ ¬Pass d (H.leaf (d.row 0)) haar a := by
  let d := Loss.full p.toChamber u s
  change ∃ a : d.indices, d.part a.val ≠ ⊥ ∧ ¬Pass d (H.leaf (d.row 0)) haar a
  by_contra! h
  obtain ⟨_,hf,hi⟩ := n.bilip
  have e : d.row 0 = hSpace T μ := by rw [Loss.full_row,sub_zero]
  have good := good_leaves vol hf hi (d := d) h (by rw [e]; exact Loss.highest_orbit p)
  have a := trivial n irr good
  rw [e] at a
  exact proper p.toChamber p.highest (irr.full H hf hi) nc (a.resolve_left u.occurs)

end QINilpotent.PaperII.RowLeaves
