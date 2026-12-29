module

public import QINilpotent.PaperII.GraphLimit.Orbit

/-! In the normalised case the identity block identifies the selected
orbit. Every principal translate now supplies the required family of
frames on almost all of its leaves. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLimit
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open GenericFrame OrbitForms WeakMinor FormSpan
open MatrixGroup Variation Adapted Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G}
    {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {J : Subgroup (V ≃ₗ[ℝ] V)} {d : ℕ}
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G}
variable {A : V →ₗ[ℝ] V}
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {ι : Type*} {P : ι → Submodule ℝ V}
    {R S : Submodule ℝ V} {a : V ≃ₗ[ℝ] V}
variable {X : Submodule ℝ (R →L[ℝ] S)} {b : Basis (Fin (d+1)) ℝ R}
    {K : V →L[ℝ] V} {U : R →L[ℝ] S}

def Preserves (H : Stratified e D i c) (B : G ≃ G) (R : Submodule ℝ V) : Prop :=
  ∀ a ∈ fullGroup H.horizontal, ∀ x, blockAt H.horizontal B x a.toLinearMap →
    push (operator a) R ∈ orbit (fullGroup H.horizontal) R

theorem preserves [Countable ι] (h : Normalised H.horizontal vol B)
    (p : PolarGroup (fullGroup H.horizontal)) (t : Graph.Flat e i R.subtypeL)
    (n : 2 ≤ finrank ℝ R) (s : Separated (finrank ℝ R) (fullGroup H.horizontal) P)
    (c : Cover (fullGroup H.horizontal) R P) : Preserves H B R := by
  obtain ⟨_,hf,hi⟩ := h.bilip
  obtain ⟨z,m⟩ := mult_membership vol hf hi t (Submodule.subtype_injective _) n
    (fun z => z.property) p s c
  have a := m 1 (Subgroup.one_mem _) 1 h.attained
  change push 1 R ∈ orbit (fullGroup H.horizontal) (P z) at a
  rw [push_one] at a
  exact fun _ u _ v => same a (m _ u _ v)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem flat (t : Graph.Flat e i R.subtypeL)
    (m : K ∈ MatrixGroup.principal (fullGroup H.horizontal)) :
    Graph.Flat e i (K.comp R.subtypeL) :=
  fun x y => Graph.commute_image (principal_sub _ m) (t x y)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem inj (R : Submodule ℝ V) (m : K ∈ MatrixGroup.principal J) :
    Function.Injective (K.comp R.subtypeL) := by
  obtain ⟨a,_,rfl⟩ := principal_sub J m
  exact a.injective.comp (Submodule.subtype_injective _)

theorem family_of [MeasurableSpace R] {ν : Measure R} {f : R → V}
    (m : K ∈ MatrixGroup.principal J) (s : Charts J X)
    (a : ∀ᵐ z ∂ν, ∃ a : V ≃ₗ[ℝ] V, fderiv ℝ f z = (operator a).comp (K.comp R.subtypeL) ∧
      push (operator a * K) R ∈ orbit J R) : Family ν J X f := by
  refine ⟨rfl,?_,?_,?_⟩
  · filter_upwards [a] with z b
    obtain ⟨a,d,_⟩ := b
    rw [d]
    exact a.injective.comp (inj R m)
  · filter_upwards [a] with z b
    obtain ⟨a,d,U,u,e⟩ := b
    dsimp only at e
    rw [d]
    exact ⟨U,u,fun v => e.symm ▸ (show (operator a) (K v.val) ∈ push (operator a * K) R
      from ⟨v.val,v.property,rfl⟩)⟩
  filter_upwards [a] with z b
  obtain ⟨a,d,u⟩ := b
  rw [d]
  have e : (operator a).comp (K.comp R.subtypeL) = (operator a * K).comp R.subtypeL := rfl
  rw [e]
  exact fun _ c => s.name_mem u c


theorem family [MeasurableSpace R] [BorelSpace R] (ν : Measure R) [IsAddHaarMeasure ν]
    (vol : Measure G) [IsHaarMeasure vol] (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (t : Graph.Flat e i R.subtypeL) (m : K ∈ MatrixGroup.principal (fullGroup H.horizontal))
    (p : Preserves H B R) (s : Charts (fullGroup H.horizontal) X) :
    ∀ᵐ x ∂vol, Family ν (fullGroup H.horizontal) X
      (Horizon.first H B (K.comp R.subtypeL) x) := by
  let T := K.comp R.subtypeL
  have q := flat t m
  obtain ⟨_,r⟩ := Horizon.uniform H hf q
  filter_upwards [Graph.sheet_ae (e := e) (i := i) (T := T) (ν := ν)
    (Energy.full_blocks H vol hf hi)] with x w
  let f := Horizon.first H B T x
  have a : ∀ᵐ z ∂ν, ∃ a : V ≃ₗ[ℝ] V, fderiv ℝ f z = (operator a).comp T ∧
      push (operator a * K) R ∈ orbit (fullGroup H.horizontal) R := by
    filter_upwards [w,(r x).ae_differentiableAt] with z u h
    obtain ⟨a,b,c⟩ := u
    exact ⟨a,ContinuousLinearMap.ext (q.block (J := ContinuousLinearMap.id ℝ V) hf c h),
      translate b (p _ b _ c) m⟩
  exact family_of m s a

end QINilpotent.PaperII.GraphLimit
