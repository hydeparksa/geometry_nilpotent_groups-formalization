module

public import QINilpotent.PaperII.SymbolLossLie.Centre

/-! A first discrepancy survives in the orthogonal complement of its kernel and hence in a highest class. -/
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

structure Model (H : Stratified e D i c) (d : Line Y μ) (m : ℕ) (f : V →ₗ[ℝ] W) : Prop where
  target : Target H f
  profile : Profile H Y μ m
  test : ∀ F, Approx H f m F → ∀ α ∈ nodes (fullGroup H.horizontal) Y,
    ∀ j, m = j+2 → ∀ v ∈ hSpace T (μ-α), ⁅F (i d.x),F (shift H d j (i v))⁆ = 0

include g

omit [FiniteDimensional ℝ W] in
theorem Model.quadratic (d : Line Y μ) (h : Quadratic H Y μ) (t : Target H f)
    (test : ∀ α ∈ nodes (fullGroup H.horizontal) Y,
      ∀ v ∈ hSpace T μ, ∀ w ∈ hSpace T (μ-α), ⁅f v,f w⁆ = 0) : Model H d 2 f := by
  refine ⟨t,h.profile g d,?_⟩
  intro F p α s j m v a
  obtain rfl : j = 0 := by omega
  rw [shift_zero,p.first,p.first,test _ s _ d.top _ a]

omit [FiniteDimensional ℝ W] in
theorem Model.cubic (d : Line Y μ) (full : Full H) (h : Cubic H Y μ) (t : Target H f)
    (test : ∀ α ∈ nodes (fullGroup H.horizontal) Y,
      ∀ v ∈ hSpace T μ, ∀ w ∈ hSpace T (μ-α), ⁅f v,⁅f v,f w⁆⁆ = 0) : Model H d 3 f := by
  refine ⟨t,h.profile g d full,?_⟩
  intro F p α s j m v a
  obtain rfl : j = 1 := by omega
  rw [shift_succ,shift_zero,p.bracket (mem_first_stratum e i _) (mem_first_stratum e i _)
    (by decide),p.first,p.first,test _ s _ d.top _ a]

variable {P : M →ₗ[ℝ] W}

theorem Factors.peak (p : Approx H f q F) (h : Factors R F P) (d : Line Y μ) (t : Target H f)
    (n : P r ≠ 0) : ∃ δ z, Peak R Y μ δ z ∧ P z ≠ 0 := by
  obtain ⟨u,i,v,j,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := P.ker) r
  rw [map_add,LinearMap.mem_ker.mp i,zero_add] at n
  have a : NontrivialOn R v := by
    unfold NontrivialOn
    by_contra! w
    apply n
    apply t.separates
    intro X x A b
    rw [← h.equivariance g p ((closed_alg g.closed).ideal.le x) b,w _ x,map_zero]
  obtain ⟨δ,z,m,k⟩ := ((h.ker g p d t).orthogonal g).peak g j a
  refine ⟨δ,z,k,fun e => k.active.ne ?_⟩
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp m z (LinearMap.mem_ker.mpr e))

variable [IsIsometricSMul G G] (bad : ¬ globalAffinity D) {m : ℕ}
include bad

theorem Model.vanish (u : Model H d m f) (p : Approx H f q F)
    (b : B₂ ∈ cycles e D 1 q) : read F B₂ = 0 := by
  obtain ⟨M,ng,ip,fd,⟨R⟩⟩ := cohomology g.polar 1 q
  obtain ⟨P,h⟩ := p.factor g R
  rw [← h ⟨B₂,b⟩]
  by_contra n
  obtain ⟨δ,z,t,v⟩ := h.peak g p d u.target n
  obtain ⟨rfl,a⟩ := t.profile g d bad u.profile
  obtain ⟨C,c,rfl⟩ := representative g t.wt
  apply v
  rw [h]
  change C.val ∈ (read F).ker
  refine simple_span g d a c _ ?_
  intro _ j l v x
  rw [LinearMap.mem_ker,read_pair,u.test F p _ a _ l v x]

end SymbolLoss

end QINilpotent.PaperII
