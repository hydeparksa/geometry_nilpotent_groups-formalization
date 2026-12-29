module

public import QINilpotent.PaperII.SymbolComplexCap.Pure

/-! Projection onto a simultaneous Carnot degree and Cartan weight. -/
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
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}

omit [FiniteDimensional ℝ V] in
theorem cut_offC (H : Stratified e D i c) (a : C' ∈ degree e D n j) (v : j ≠ q) :
    base (cut H n q) C' = 0 := by
  rw [base_ker]
  exact ⟨cut_off H (degree_iff.mp a).1 v,cut_off H (degree_iff.mp a).2 v⟩

noncomputable def piece (K : ChamberC H ι) (μ : ι → ℝ) (n q : ℕ) (δ : ι → ℝ) :=
  let b := Classical.choice (K.ch_spectrum n)
  (b.mask (label q μ δ)).choose.comp (base (cut H n q))

theorem piece_on (m : PureC K μ q δ C') : piece K μ n q δ C' = C' := by
  unfold piece
  dsimp only
  rw [LinearMap.comp_apply,(degree_cut H).mp m.deg]
  exact ((Classical.choice (K.ch_spectrum n)).mask _).choose_spec.1 m.wt

theorem piece_off (m : PureC K μ j κ C') (v : (j,κ) ≠ (q,δ)) : piece K μ n q δ C' = 0 := by
  unfold piece
  dsimp only
  rw [LinearMap.comp_apply]
  by_cases t : j = q
  · subst j
    rw [(degree_cut H).mp m.deg]
    exact ((Classical.choice (K.ch_spectrum n)).mask _).choose_spec.2
      (fun z => v (Prod.ext rfl (sub_right_injective (show q • μ - κ = q • μ - δ from z)))) m.wt
  rw [cut_offC H m.deg t,map_zero]

theorem piece_pure (K : ChamberC H ι) (μ : ι → ℝ) (q : ℕ) (δ : ι → ℝ)
    (C : Vec (Chain L n)) : PureC K μ q δ (piece K μ n q δ C) := by
  induction C using pureC_induction K μ with
  | zero => rw [map_zero]; exact pure_zeroC _ _ _ _ _
  | add x y h k => rw [map_add]; exact h.add k
  | mul t x r =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ r.deg,fun i => by rw [map_smul,r.wt i,smul_comm]⟩
  | base j κ C h =>
    by_cases v : (j,κ) = (q,δ)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
      rwa [piece_on h]
    rw [piece_off h v]
    exact pure_zeroC _ _ _ _ _

theorem piece_bd (K : ChamberC H ι) (μ : ι → ℝ) (q : ℕ) (δ : ι → ℝ)
    (C : Vec (Chain L (n+1))) : bd H n (piece K μ (n+1) q δ C) = piece K μ n q δ (bd H n C) := by
  induction C using pureC_induction K μ with
  | zero => simp
  | add x y h k => rw [map_add,map_add,map_add,map_add,h,k]
  | mul t x r => rw [map_smul,map_smul,map_smul,map_smul,r]
  | base j κ C h =>
    by_cases v : (j,κ) = (q,δ)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
      rw [piece_on h,piece_on h.boundary]
    rw [piece_off h v,piece_off h.boundary v,map_zero]

end SymbolComplex

end QINilpotent.PaperII
