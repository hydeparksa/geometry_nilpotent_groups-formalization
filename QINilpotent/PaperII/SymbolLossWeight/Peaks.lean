module

public import QINilpotent.PaperII.SymbolLossWeight.Representative

/-! Simple positive roots suffice to test whether a class is highest. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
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
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {g : Generated (fullGroup H.horizontal) Y μ}

theorem killed (g : Generated (fullGroup H.horizontal) Y μ)
    (h : ∀ α ∈ nodes (fullGroup H.horizontal) Y, ∀ X ∈ rootSpace (fullGroup H.horizontal) T α,
      R.ρ.d X r = 0) : Killed R Y r := by
  let S : Submodule ℝ (V →L[ℝ] V) := {
    carrier := {X | X ∈ alg (fullGroup H.horizontal) ∧ R.ρ.d (X†) r = 0}
    zero_mem' := ⟨Submodule.zero_mem _,by rw [map_zero,map_zero];rfl⟩
    add_mem' := fun {A B} a b => ⟨Submodule.add_mem _ a.1 b.1,by
      rw [map_add,map_add,add_apply,a.2,b.2,zero_add]⟩
    smul_mem' := fun t A a => ⟨Submodule.smul_mem _ t a.1,by
      rw [map_smul,map_smul,smul_apply,a.2,smul_zero]⟩ }
  have closed : BracketClosed S := by
    intro X Z x z
    refine ⟨closed_alg g.closed x.1 z.1,?_⟩
    rw [br_adj,R.ρ.d_br g.closed (adj_alg g.closed g.polar z.1) (adj_alg g.closed g.polar x.1)]
    change R.ρ.d (Z†) (R.ρ.d (X†) r) - R.ρ.d (X†) (R.ρ.d (Z†) r) = 0
    rw [x.2,z.2,map_zero,map_zero,sub_zero]
  have base : ∀ α ∈ nodes (fullGroup H.horizontal) Y, rootSpace (fullGroup H.horizontal) T (-α) ≤ S := by
    intro α m X x
    have u := g.torus.adj_root g.closed g.polar x
    rw [neg_neg] at u
    exact ⟨x.1,h _ m _ u⟩
  intro X x
  have t := Diagram.generate g.toChamber closed base (g.torus.adj_raising g.closed g.polar x)
  simpa only [ContinuousLinearMap.adjoint_adjoint] using t.2

theorem Killed.fixed (g : Generated (fullGroup H.horizontal) Y μ)
    (k : Killed R Y r) (m : X ∈ raising (fullGroup H.horizontal) Y) :
    R.ρ.act (NormedSpace.exp X) r = r := by
  rw [exp_as_flow,R.ρ.fixes g.closed (raising_le _ _ m) (k _ m)]

theorem simple_fixed (g : Generated (fullGroup H.horizontal) Y μ)
    (m : B₂ ∈ cycles e D 1 q) (e : SimpleFixed H Y B₂) :
    Killed R Y (R.cls ⟨B₂,m⟩) := by
  apply killed g
  intro α h X x
  obtain ⟨P⟩ := projection g.polar (kernel_stable H 1)
  have f (t : ℝ) : R.ρ.act (flow X t) (R.cls ⟨B₂,m⟩) = R.cls ⟨B₂,m⟩ := by
    rw [← R.project_on P m,← R.project_op P (g.closed.line x.1 t),flow,e α h _
      ((rootSpace _ _ _).smul_mem _ x)]
  have l := Detection.vector_deriv R.ρ X (R.cls ⟨B₂,m⟩)
  simp_rw [f] at l
  exact l.unique (hasDerivAt_const _ _)

theorem NontrivialOn.of_positive (R : Cohomology H 1 q M)
    (h : r ∈ weight (R.ρ.axis T) (label q μ δ)) (m : r ≠ 0)
    (z : Z.val ∈ derived (alg (fullGroup H.horizontal))) (a : 0 < label q μ δ Z) :
    NontrivialOn R r := by
  refine ⟨_,z,?_⟩
  rw [mem_weight_rep.mp h]
  exact smul_ne_zero a.ne' m

theorem NontrivialOn.of_root (g : Generated (fullGroup H.horizontal) Y μ)
    (x : X ∈ rootSpace (fullGroup H.horizontal) T α) (h : α ≠ 0) (m : R.ρ.d X r ≠ 0) :
    NontrivialOn R (R.ρ.d X r) := by
  refine ⟨_,(stable_alg g.closed g.polar).derived_stable (root_derived g.torus.le x h),?_⟩
  rw [R.ρ.d_adj]
  intro y
  apply m
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← ContinuousLinearMap.adjoint_inner_right,y,inner_zero_right]

end SymbolLoss

end QINilpotent.PaperII
