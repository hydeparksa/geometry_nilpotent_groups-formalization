module

public import QINilpotent.PaperII.Graph.Directions

/-! Irreducibility of a summand is expressed by the
generation of that summand by every non-zero vector. Transport
the source triple while keeping the observed assignment fixed. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d a b : ι}
    {z : V}
open Variation MatrixGroup Orbit
variable {M : Subgroup (V ≃ₗ[ℝ] V)} {E F : Submodule ℝ V} {X : V →L[ℝ] V}

structure Simple (M : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) : Prop where
  ne : E ≠ ⊥
  stable : ∀ X ∈ principal M, X ∈ preserving E
  generates : ∀ v ∈ E, v ≠ 0 → E ≤ cyclic M (Submodule.span ℝ ({v} : Set V))

def Edge (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E F : Submodule ℝ V) :=
  ∃ v ∈ E, ∃ w ∈ E, LinearIndependent ℝ ![v,w] ∧
    ∃ u ∈ F, u ≠ 0 ∧ e.ad (i v) (i u) = 0 ∧ e.ad (i w) (i u) = 0

omit [Finite ι] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem commute_image (m : X ∈ operators (fullGroup H.horizontal)) (f : e.ad (i v) (i w) = 0) :
    e.ad (i (X v)) (i (X w)) = 0 := by
  have l := Retract.extend_lift H (subset_closure m)
  have p := l.generator v (i w)
  rw [f,map_zero,l.first] at p
  exact p.symm

omit [Finite ι] in
theorem all_directions (r : Decomposition H.horizontal R)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (s : ∀ j, Simple (fullGroup H.horizontal) (R j))
    (p : Edge e i (R a) (R b)) (ne : a ≠ b) (hz : z ∈ R a) (nz : z ≠ 0) (d : ι) :
    R b ≤ directions H.smooth i (indicator_local H (μ := μ) hf z (R d)) := by
  obtain ⟨v,hv,w,hw,ind,u,hu,nu,f,g⟩ := p
  refine ((s b).generates u hu nu).trans (cyclic_le ?_)
  intro X hx y hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul]
  apply Submodule.smul_mem
  have m := principal_sub _ hx
  have inj : Function.Injective X := by
    obtain ⟨j,_,rfl⟩ := m
    exact j.injective
  have lin := ind.map' X.toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  rw [show X.toLinearMap ∘ ![v,w] = ![X v,X w] by funext l; fin_cases l <;> rfl] at lin
  exact one_direction r hf hi ((s a).stable _ hx _ hv) ((s a).stable _ hx _ hw) lin
    ((s b).stable _ hx _ hu) ne (commute_image m f) (commute_image m g) hz nz d

omit [Finite ι] in
theorem edge_event (r : Decomposition H.horizontal R)
    (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (s : ∀ j, Simple (fullGroup H.horizontal) (R j))
    (p : Edge e i (R a) (R b)) (ne : a ≠ b) (hu : u ∈ R b) (d : ι) :
    Invariant H.horizontal μ u (imageEvent H.horizontal B (R a) (R d)) := by
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (s a).ne
  refine scalar_flow H (indicator_local H hf z (R d))
    (all_directions r hf hi s p ne hz nz d hu) ?_
  filter_upwards [H.ae_block μ hf] with x hx
  obtain ⟨A,m⟩ := hx
  rw [indicator_eval r hf hi hz nz m]
  refine ⟨fun h => ⟨A,m,h⟩,?_⟩
  rintro ⟨U,u,p⟩
  rwa [m.unique u]

end QINilpotent.PaperII.Graph
