module

public import QINilpotent.PaperII.SymbolTestComplex.Invariant

/-! Restriction and cup product on a complex highest class, evaluated on homogeneous cycles. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {u' v' : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G ≃ G}
    {f : Frame H Y μ} {τ η : Form L (n+1)}
    {R : Cohomology H n q M} {P : Gauge H n} {d : Line Y μ}
    {p : Paired f vol F q τ η}

namespace Cohomology

structure Highest (R : Cohomology H n q M) (Y : T) (μ δ : T →ₗ[ℝ] ℝ)
    (w : M →ₗ[ℝ] ℂ) : Prop where
  ne : w ≠ 0
  eigen : ∀ Z : T, ∀ z, w (R.ρ.act (normal μ Z) z) = Real.exp (-δ Z) • w z
  fixed : ∀ X ∈ lowering (fullGroup H.horizontal) Y, ∀ z, w (R.ρ.act (NormedSpace.exp X) z) = w z

/-- Homogeneous evaluation of the restriction to the ideal. -/
def Restricted (R : Cohomology H n q M) (d : Line Y μ) (δ : T →ₗ[ℝ] ℝ) (w : M →ₗ[ℝ] ℂ) :=
  ∃ B : cycles e D n q, Pure H μ q δ B.val ∧ cap (axis H d.α) _ B.val = 0 ∧ w (R.cls B) ≠ 0

/-- Homogeneous evaluation of multiplication by the highest covector. -/
def Multiplied (R : Cohomology H n q M) (d : Line Y μ) (δ : T →ₗ[ℝ] ℝ) (w : M →ₗ[ℝ] ℂ) :=
  ∃ C : Chain L (n+2), Pure H μ (q+1) δ C ∧ Cycle e C ∧
    ∃ B : cycles e D n q, cap (axis H d.α) _ C = B.val ∧ w (R.cls B) ≠ 0

def Criterion (R : Cohomology H n q M) (d : Line Y μ) (S : Submodule ℂ (M →ₗ[ℝ] ℂ)) :=
  ∀ ⦃δ w⦄, w ∈ S → R.Highest Y μ δ w →
    (NoHigher H Y μ n q δ ∧ R.Restricted d δ w) ∨ R.Multiplied d δ w

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem highest_of_row (g : Generated (fullGroup H.horizontal) Y μ) (f : Frame H Y μ)
    {b : Chain L (n+1) →ₗ[ℝ] ℂ} (z : b ≠ 0) (h : Single H μ δ b) (v : HighestRow H Y b)
    (s : ∀ C, w (R.project P C) = b C) : R.Highest Y μ δ w := by
  constructor
  · intro l
    apply z
    apply LinearMap.ext
    intro C
    rw [← s,l]
    rfl
  · intro Z t
    obtain ⟨C,rfl⟩ := R.project_onto P t
    rw [← R.project_op P (normal_mem g Z),s,s]
    exact h.eigen f Z C
  · intro X m t
    obtain ⟨C,rfl⟩ := R.project_onto P t
    rw [← R.project_op P (principal_sub _ (g.closed.exp_principal (raising_le _ _ m))),s,s]
    exact v X m C

theorem no_symbol (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (p : Paired f vol F q τ η) (N : Normalised H.horizontal vol F)
    (t : R.Displays w τ η) (stable : R.Stable S) (m : w ∈ S) (test : R.Criterion d S) :
    p.NoSymbol := by
  intro ξ z r a
  by_contra v
  obtain ⟨δ,b,h,k,l,y⟩ := highest g d p.cov a z v f
  obtain ⟨w',s,u⟩ := row_mem p N t stable m h
  have j := highest_of_row g f k l y u
  obtain ⟨χ⟩ := h.evaluation
  rcases test s j with ⟨n,B,e,r,v⟩|⟨C,e,r,B,a,v⟩
  · apply v
    rw [← R.project_on p.re.proj B.property,u]
    exact Normal.restriction χ p.normal g (act_brackets H) n d.α d.axis_apply
      d.top d.unit e B.property.1 r
  · apply v
    rw [← R.project_on p.re.proj B.property,u,← a]
    exact Normal.cup χ p.normal (act_brackets H) d.α d.axis_apply e r

theorem fixes (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (N : Normalised H.horizontal vol F) (stable : R.Stable S) (test : R.Criterion d S)
    (r : a ∈ fullGroup H.horizontal) (b : essentialBlock H.horizontal vol F a.toLinearMap)
    (m : w ∈ S) (z : M) : w (R.ρ.act (operator a) z) = w z := by
  obtain ⟨τ,h,η,l,t⟩ := R.display w
  obtain ⟨f⟩ := frame g
  obtain ⟨_,hf,_⟩ := N.bilip
  obtain ⟨p⟩ := paired g f vol hf.locallyLipschitz h l
  obtain ⟨C,rfl⟩ := R.onto z
  obtain ⟨x,y⟩ := p.fixes N (no_symbol g d p N t stable m test) C.property b
  rw [← R.transform (extend_realises H r),t,t,x,y]

end Cohomology

end SymbolTest

end QINilpotent.PaperII
