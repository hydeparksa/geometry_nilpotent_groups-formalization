module

public import QINilpotent.PaperII.SymbolComplexGrading.Diagonal

/-! A homogeneous complex boundary with specified loss has a primitive with the same degree and loss. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

theorem boundaryC_lift (a : PureC K μ q δ B') (h : B' ∈ (boundaries H n q).baseChange ℂ) :
    ∃ C : Vec (Chain L (n+2)), PureC K μ q δ C ∧ bd H (n+1) C = B' := by
  obtain ⟨r,s⟩ := mem_base.mp h
  obtain ⟨x,u,t⟩ := boundaries_iff.mp r
  obtain ⟨y,v,g⟩ := boundaries_iff.mp s
  have b : inc x + Complex.I • inc y ∈ degree e D (n+2) q :=
    Submodule.add_mem _ (mem_inc.mpr u) (Submodule.smul_mem _ _ (mem_inc.mpr v))
  have w : bd H (n+1) (inc x + Complex.I • inc y) = B' := by
    rw [bd,map_add,map_smul,base_inc,base_inc,t,g,expansion]
  obtain ⟨f⟩ := K.ch_spectrum (n+2)
  have st (t) (z) (d : z ∈ degree e D (n+2) q) : K.ch _ t z ∈ degree e D (n+2) q := by
    rw [degree_cut H]
    exact (action_cut H (K.in_alg t) z q).trans (congrArg _ ((degree_cut H).mp d))
  obtain ⟨C,c,d,t⟩ := f.lift _ (fun t => action_bd H (K.in_alg t)) _ st a.wt b w
  exact ⟨C,⟨c,d⟩,t⟩

omit [FiniteDimensional ℝ V] in
theorem projected_cycle (P : Gauge H n) (B : Vec (Chain L (n+1))) :
    bd H n (base P.P B) = 0 := by
  rw [bd,base_ker,re_base,im_base]
  exact ⟨P.mem _,P.mem _⟩

omit [FiniteDimensional ℝ V] in
theorem projected_on (P : Gauge H n) (t : bd H n B' = 0) : base P.P B' = B' := by
  rw [bd,base_ker] at t
  exact base_fix.mpr ⟨P.fixes t.1,P.fixes t.2⟩

def NoHigherC (K : ChamberC H ι) (μ : ι → ℝ) (n q : ℕ) (δ : ι → ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃κ⦄, δ-κ ∈ K.gaps μ → ∀ ⦃B : Vec (Chain L (n+1))⦄,
    PureC K μ j κ B → bd H n B = 0 → B ∈ (boundaries H n j).baseChange ℂ

theorem NoHigherC.eliminate (a : NoHigherC K μ n q δ) (P : Gauge H n)
    (b : PureC K μ j κ B') (l : q < j) (c : δ-κ ∈ K.gaps μ) :
    ∃ C : Vec (Chain L (n+2)), PureC K μ j κ C ∧ bd H (n+1) C = base P.P B' :=
  boundaryC_lift (b.gauge P) (a l c (b.gauge P) (projected_cycle P _))

end SymbolComplex

end QINilpotent.PaperII
