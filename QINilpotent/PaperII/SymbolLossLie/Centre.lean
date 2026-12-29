module

public import QINilpotent.PaperII.SymbolLossLie.Flow

/-! Central infinitesimal automorphisms act by scalars on every homogeneous degree. -/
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
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W} {F : L →ₗ[ℝ] W} {A : End ℝ W}
variable (g : Generated (fullGroup H.horizontal) Y μ)

include g

theorem scalar_centre (d : Line Y μ) (m : X ∈ centre (alg (fullGroup H.horizontal))) :
    ∃ t : ℝ, ∀ v, X v = t • v := by
  have b := ((mem_centre (closed_alg g.closed) (stable_alg g.closed g.polar)).mp m).2
  have w : X d.x ∈ hSpace T μ := by
    refine mem_hSpace.mpr fun Z => ?_
    have h := apply_br (b _ (g.torus.le Z.property)) d.x
    rw [mem_hSpace.mp d.top Z,map_smul] at h
    exact (h.trans (add_zero _)).symm
  let t := d.α (X d.x)
  let E := LinearMap.ker (X.toLinearMap - t • LinearMap.id)
  have f (x : V) : x ∈ E ↔ X x = t • x := by
    change X x - t • x = 0 ↔ _
    exact sub_eq_zero
  have p : Orbit.cyclic (fullGroup H.horizontal) (hSpace T μ) ≤ E := by
    refine simple_suffices g.toChamber g.highest ?_ ?_
    · intro v h
      rw [f,← d.scalar h,map_smul,← d.scalar w,smul_comm]
    · intro α _ Y y x e
      rw [f,apply_br (b _ y.1),(f _).mp e,map_smul]
      exact add_zero _
  rw [g.spans] at p
  exact ⟨t,fun v => (f v).mp (p Submodule.mem_top)⟩

theorem scalar_differential (R : Cohomology H 1 q M) (d : Line Y μ)
    (m : X ∈ centre (alg (fullGroup H.horizontal))) (r : M) : ∃ t : ℝ, R.ρ.d X r = t • r := by
  obtain ⟨t,x⟩ := scalar_centre g d m
  have eq (s : ℝ) : R.ρ.act (flow X s) r = Real.exp (s * (q * t)) • r := by
    have e₁ : flow X s = Real.exp (s*t) • 1 :=
      ContinuousLinearMap.ext fun v => flow_eigen (x v) s
    have e₂ := extend_dilation H (Real.exp_pos (s*t))
    obtain ⟨a,ma,v⟩ := g.closed.line m.1 s
    rw [← e₁,← v] at e₂
    have h : Realises H a (D.linear e (Real.exp (s*t))) := e₂ ▸ extend_realises H ma
    obtain ⟨C,rfl⟩ := R.onto r
    rw [← v,← R.transform h,show s * (q * t) = q * (s * t) by ring,Real.exp_natCast_mul,
      ← map_smul]
    apply congrArg R.cls
    apply Subtype.ext
    exact ContinuousLinearMap.ext (C.property.2 _ (Real.exp_pos _))
  have h := Detection.vector_deriv R.ρ X r
  simp_rw [eq] at h
  have z := (((hasDerivAt_id' (0:ℝ)).mul_const (q * t)).exp).smul_const r
  exact ⟨_,h.unique z⟩

theorem Factors.ker {P : M →ₗ[ℝ] W} (p : Approx H f q F) (h : Factors R F P)
    (d : Line Y μ) (t : Target H f) : InfStable R P.ker := by
  intro X x r r₀
  obtain ⟨B,b,C,u,rfl⟩ := centre_parts (closed_alg g.closed) (stable_alg g.closed g.polar) x
  obtain ⟨m,e⟩ := scalar_differential g R d b r
  obtain ⟨A,a⟩ := t.action _ u
  rw [map_add,add_apply,e]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ r₀) ?_
  have z := h.equivariance g p ((closed_alg g.closed).ideal.le u) a r
  rw [LinearMap.mem_ker,z,LinearMap.mem_ker.mp r₀,map_zero]

end SymbolLoss

end QINilpotent.PaperII
