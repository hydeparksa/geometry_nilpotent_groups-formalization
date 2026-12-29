module

public import QINilpotent.PaperII.GraphLimit.Transport

/-! The same graph law holds on almost every translate. Only two
consequences of the common limit are needed, for degrees one and n. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLimit
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open GenericFrame OrbitForms WeakMinor FormSpan
open MatrixGroup Variation Adapted Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {f g : E → G} {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {J : Subgroup (V ≃ₗ[ℝ] V)} {d : ℕ} [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsAddHaarMeasure ν]
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G} {T : E →L[ℝ] V}
variable {A : V →ₗ[ℝ] V}
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {ι : Type*} {P : ι → Submodule ℝ V}
    {R S : Submodule ℝ V} {u : E → V} {a : V ≃ₗ[ℝ] V}
variable {X : Submodule ℝ (R →L[ℝ] S)} {b : Basis (Fin (d+1)) ℝ R}
    {M : E →L[ℝ] V} {K : V →L[ℝ] V} {U : R →L[ℝ] S}

omit [SecondCountableTopology G] [BorelSpace G] in
theorem common (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (t : Graph.Flat e i T) (inj : Function.Injective T) (p : PolarGroup J) (j : ClosedGroup J)
    (w : ∀ i, GraphLabel.Kernel X (b i))
    (h : ∀ᵐ x ∂vol, Family ν J X (Horizon.first H B T x)) :
    ∃ M : E →L[ℝ] V, Visible J R M ∧ ∀ᵐ x ∂vol, Fixed ν J R S (Horizon.first H B T x) M := by
  obtain ⟨_,r⟩ := Horizon.uniform H hf t
  obtain ⟨g,f⟩ := Horizon.conclusion H ν hf hi t inj
  have a : ∀ᵐ x ∂vol, ∃ M, Fixed ν J R S (Horizon.first H B T x) M := by
    filter_upwards [h] with x v
    obtain ⟨M,q,y⟩ := v.graph p j (r x) w (approximates H hf hi t inj x)
    exact ⟨M,q,y⟩
  obtain ⟨x,v,M,z⟩ := (h.and a).exists
  have m : Supported J R (WeakMinor.null ν g (finrank ℝ E)) :=
    fun α q => f.transfer x _ (supported v.carries α q)
  have s := z.transfer (f.transfer x 1)
  refine ⟨M,z.visible,?_⟩
  filter_upwards [a] with y q
  obtain ⟨N,u⟩ := q
  exact s.change (u.transfer (f.transfer y 1)) u p j v.dim f.rank m

omit [SecondCountableTopology G] [BorelSpace G] in
theorem block (hf : LipschitzWith k B) (t : Graph.Flat e i T)
    (m : blockAt H.horizontal B x a.toLinearMap)
    (h : ∀ᵐ y ∂vol, Fixed ν J R S (Horizon.first H B T y) M)
    (k : K ∈ MatrixGroup.principal J) (s : Transverse R K M) :
    Lies (name R S K M) K ((operator a).comp T) := by
  apply lies_of_test
  intro ξ v
  have q : Dense {y | test (name R S K M) K ξ ∈
      WeakMinor.null ν (Horizon.first H B T y) 1} :=
    Measure.dense_of_ae (h.mono fun _ e => test_zero (e.lies K k s) ξ)
  exact Horizon.at_block hf t m q v

omit [SecondCountableTopology G] [BorelSpace G] in
theorem blocks (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (t : Graph.Flat e i T) (inj : Function.Injective T) (p : PolarGroup J) (j : ClosedGroup J)
    (w : ∀ i, GraphLabel.Kernel X (b i))
    (h : ∀ᵐ x ∂vol, Family ν J X (Horizon.first H B T x))
    (o : blockAt H.horizontal B 1 LinearMap.id) (v : Visible J R T)
    (m : blockAt H.horizontal B x a.toLinearMap) :
    Related J (joint R S) T ((operator a).comp T) := by
  obtain ⟨M,q,r⟩ := common hf hi t inj p j w h
  obtain ⟨y,z⟩ := h.exists
  apply related_of_graph j
  filter_upwards [mem j,transverse j v z.dim,transverse j q z.dim] with K l u g
  have e : Lies (name R S K M) K T := block (a := 1) hf t o r l g
  rw [Lies.unique u e]
  exact ⟨u,block hf t m r l g⟩

end QINilpotent.PaperII.GraphLimit
