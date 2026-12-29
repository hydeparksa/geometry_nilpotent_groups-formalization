module

public import QINilpotent.PaperII.SymbolComplexGrading.Frame

/-! Complex chains homogeneous for Carnot dilations and simultaneous Cartan operators. -/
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

structure PureC (K : ChamberC H ι) (μ : ι → ℝ) (q : ℕ) (δ : ι → ℝ) (C : Vec (Chain L n)) : Prop where
  deg : C ∈ degree e D n q
  wt : Eig (K.ch n) (label q μ δ) C

theorem PureC.boundary (a : PureC K μ q δ B') : PureC K μ q δ (bd H n B') :=
  ⟨degree_bd H a.deg, a.wt.image _ (fun t => action_bd H (K.in_alg t))⟩

theorem PureC.gauge (a : PureC K μ q δ B') (P : Gauge H n) : PureC K μ q δ (base P.P B') :=
  ⟨mem_map (fun _ m => P.degree m) a.deg,
    a.wt.image _ (fun t => action_gauge H (K.in_alg t) P)⟩

theorem PureC.ins (a : PureC K μ q δ C') (b : LetterC K μ j κ x') :
    PureC K μ (j+1+q) (κ+δ) (ins n x' C') := by
  refine ⟨degree_ins H b.layer a.deg,?_⟩
  rw [label_add]
  intro t
  rw [show K.ch _ t (SymbolComplex.ins n x' C') =
      SymbolComplex.ins n (K.lie t x') C' + SymbolComplex.ins n x' (K.ch _ t C') from
    action_ins H (K.in_alg t) x' C', b.wt t,a.wt t,map_smul,LinearMap.smul_apply,map_smul,
    ← add_smul,Pi.add_apply,Complex.ofReal_add]

theorem FrameC.contract (f : FrameC K μ) (k : Fin (finrank ℂ (Vec L)))
    (a : PureC K μ j δ B') (z : con n (f.basis.coord k) B' ≠ 0) :
    ∃ s, j = f.level k+1+s ∧ PureC K μ s (δ-f.loss k) (con n (f.basis.coord k) B') := by
  obtain ⟨s,e,b⟩ := degree_con H a.deg (f.dual_coord k) z
  refine ⟨s,e,b,fun t => ?_⟩
  have v := action_con H (K.in_alg t) (f.basis.coord k) B'
  have p : (f.basis.coord k).comp (dl H (K.axis t)) =
      (label (f.level k+1) μ (f.loss k) t : ℂ) • f.basis.coord k :=
    LinearMap.ext (f.dual_eig k t)
  rw [show dc H _ (K.axis t) B' = _ from a.wt t,map_smul,p,map_smul,LinearMap.smul_apply] at v
  apply add_left_cancel (a := (label (f.level k+1) μ (f.loss k) t : ℂ) • con n (f.basis.coord k) B')
  change _ + dc H _ (K.axis t) _ = _
  rw [← v,← add_smul,← Complex.ofReal_add,← Pi.add_apply,← label_add,e,add_sub_cancel]

end SymbolComplex

end QINilpotent.PaperII
