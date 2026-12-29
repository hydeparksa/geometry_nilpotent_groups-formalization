module

public import QINilpotent.PaperII.SymbolComplexGrading.Letters

/-! A complex frame adapted at once to Carnot degree and Cartan weight. -/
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

structure FrameC (K : ChamberC H ι) (μ : ι → ℝ) where
  basis : Basis (Fin (finrank ℂ (Vec L))) ℂ (Vec L)
  level : Fin (finrank ℂ (Vec L)) → ℕ
  loss : Fin (finrank ℂ (Vec L)) → (ι → ℝ)
  letter : ∀ j, LetterC K μ (level j) (loss j) (basis j)

theorem frameC (K : ChamberC H ι) (μ : ι → ℝ) : Nonempty (FrameC K μ) := by
  obtain ⟨f,t⟩ := frame_of_span (A := K.lie) (lettersC_span K μ) (by
    rintro x ⟨_,_,a⟩
    exact ⟨_,a.wt⟩)
  choose l w h using t
  exact ⟨f.basis,l,w,h⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem layer_scale (H : Stratified e D i c) (a : x' ∈ layer e i k) (s : ℝ) (p : 0 < s) :
    base (D.linear e s).toLinearMap x' = s^(k+1) • x' := by
  refine sub_induction (motive := fun x => base (D.linear e s).toLinearMap x =
    s^(k+1) • x) a ?_ ?_ ?_
  · intro x h
    rw [base_inc,ContinuousLinearMap.coe_coe,H.weight h p,map_smul]
  · intro u v b d
    rw [map_add,b,d,smul_add]
  intro t u b
  rw [map_smul,b,smul_comm]

namespace FrameC

variable (f : FrameC K μ) (j : Fin (finrank ℂ (Vec L)))

noncomputable def spectrum : Spectrum K.lie :=
  ⟨f.basis,fun i => label (f.level i+1) μ (f.loss i),fun i => (f.letter i).wt⟩

theorem dual_eig : RowEig K.lie (label (f.level j+1) μ (f.loss j)) (f.basis.coord j) :=
  f.spectrum.coord j

theorem dual_coord : Coord e D (f.level j+1) (f.basis.coord j) := by
  intro r p
  let A := base (D.linear e r).toLinearMap
  have t : (f.basis.coord j).comp A = r^(f.level j+1) • f.basis.coord j := by
    apply f.basis.ext
    intro k
    rw [LinearMap.comp_apply,LinearMap.smul_apply,show A (f.basis k) = _ from
      layer_scale H (f.letter k).layer r p,LinearMap.map_smul_of_tower]
    by_cases v : j = k
    · rw [v]
    simp [v]
  exact LinearMap.congr_fun t

theorem loss_gap (a : κ-δ ∈ K.gaps μ) : κ-(δ-f.loss j) ∈ K.gaps μ := by
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact (K.gaps μ).add_mem a (f.letter j).gap

end FrameC

end SymbolComplex

end QINilpotent.PaperII
