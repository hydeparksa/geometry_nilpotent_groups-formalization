module

public import QINilpotent.PaperII.OmittedPair.Trace

/-! The quadratic contraction in the transverse directions is unchanged by the entire compact chamber group. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {F : E →ₗ⁅ℝ⁆ E} {ξ : I → E}
namespace Tower
variable {f : Frame P U r} {d : Data (fullGroup H.horizontal) Y α U}
    {h : Summit (fullGroup H.horizontal) Y μ x} {g : μ (coroot α) = r}

structure Change (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (X : V →L[ℝ] V) (A : E →ₗ⁅ℝ⁆ E) : Prop where
  top : A f.p = f.p
  lower : ∀ u, A (f.F u) = f.F (d.change X u)
  trace : ∀ a b, P.T (A a) (A b) = P.T a b

def Changes (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (μ : T →ₗ[ℝ] ℝ) (b : E) :=
  ∀ X, Based (fullGroup H.horizontal) Y μ α X → ∃ A, Change f d X A ∧ A b = b

noncomputable def opposite (P : PeriodicModel.Pair ℝ E) (b : E) :=
  traceForm P (fun _ : Unit => b)

noncomputable def lowers (f : Frame P U r) (b : OrthonormalBasis I ℝ U) :=
  traceForm P (fun i => f.F (b i))

theorem Changes.opposite (p : Changes f d μ b) :
    Invariant f d μ (opposite P b) := by
  intro X m
  obtain ⟨A,a,k⟩ := p X m
  refine ⟨A,a.top,a.lower,fun x y => ?_⟩
  have t (z) : P.T b (A z) = P.T b z := by simpa only [k] using a.trace b z
  simp only [Tower.opposite,trace_apply,t]

theorem Changes.lowers (p : Changes f d μ b) (w : OrthonormalBasis I ℝ U) :
    Invariant f d μ (lowers f w) := by
  intro X m
  obtain ⟨A,a,_⟩ := p X m
  refine ⟨A,a.top,a.lower,fun x y => ?_⟩
  let f₁ (x) := (P.T.flip (A x)).comp f.F
  have t (u : U) (x : E) : f₁ x (d.change X u) = P.T (f.F u) x := by
    change P.T (f.F (d.change X u)) (A x) = _
    rw [← a.lower,a.trace]
  have z := d.trace m.chamber w ((LinearMap.mul ℝ ℝ).comp (f₁ x)) (f₁ y)
  simp only [LinearMap.comp_apply,LinearMap.mul_apply',t] at z
  exact z.symm

end Tower

end QINilpotent.PaperII.RankOne
