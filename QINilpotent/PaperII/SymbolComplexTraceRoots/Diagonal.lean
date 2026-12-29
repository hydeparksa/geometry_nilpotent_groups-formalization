module

public import QINilpotent.PaperII.SymbolComplexTraceRoots.Pairing

/-! The trace form is the sum of products of the horizontal diagonal entries. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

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
variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup J] [Module ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace TraceRoots
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    {A' : Spectrum K.hor}

variable (f : Spectrum K.hor)

noncomputable def entry (j : Fin (finrank ℂ (Vec V))) :=
  (f.basis.coord j).comp ((dv H).flip (f.basis j))

theorem entry_apply (j : Fin (finrank ℂ (Vec V))) (X : Vec (V →L[ℝ] V)) :
    entry f j X = f.basis.coord j (dv H X (f.basis j)) := rfl

theorem entry_axis (j : Fin (finrank ℂ (Vec V))) (t : ι) :
    entry f j (K.axis t) = (f.wt j t : ℂ) := by
  rw [entry_apply,show dv H (K.axis t) (f.basis j) = _ from f.eig j t,map_smul]
  simp

theorem eigen (m : X' ∈ K.cartan) (j : Fin (finrank ℂ (Vec V))) :
    dv H X' (f.basis j) = entry f j X' • f.basis j := by
  induction m using Submodule.span_induction with
  | mem Z v =>
    obtain ⟨t,rfl⟩ := v
    rw [entry_axis]
    exact f.eig j t
  | zero => rw [map_zero,LinearMap.zero_apply,map_zero,zero_smul]
  | add v w _ _ p t => rw [map_add,LinearMap.add_apply,p,t,map_add,add_smul]
  | smul s v _ p => rw [map_smul,LinearMap.smul_apply,p,map_smul,smul_smul,smul_eq_mul]

theorem trace_diag (m : X' ∈ K.cartan) (Y : Vec (V →L[ℝ] V)) :
    traceForm V X' Y = ∑ j, entry f j X' * entry f j Y := by
  rw [traceForm_symm,traceForm_eq H,LinearMap.trace_eq_matrix_trace _ f.basis,Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change f.basis.coord j (dv H Y (dv H X' (f.basis j))) = _
  rw [eigen f m,map_smul,map_smul,smul_eq_mul]
  rfl

theorem diagonal_ext (m : X' ∈ K.cartan)
    (t : ∀ j, entry f j X' = 0) : X' = 0 := by
  apply dv_injective H
  rw [map_zero]
  apply f.basis.ext
  intro j
  rw [eigen f m,t,zero_smul,LinearMap.zero_apply]

end TraceRoots

end SymbolComplex

end QINilpotent.PaperII
