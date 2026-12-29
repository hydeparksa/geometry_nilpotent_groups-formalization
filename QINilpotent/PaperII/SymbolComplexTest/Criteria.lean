module

public import QINilpotent.PaperII.SymbolComplexEliminate.Restriction
public import QINilpotent.PaperII.SymbolComplexTop.Theorem
public import QINilpotent.PaperII.SymbolTestComplex.Test

/-! The complex restriction and cup tests as nonvanishing on cycles. These tests require no choice of representative of the cohomology class. -/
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
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}

noncomputable abbrev sub (e : ExpChart G L) (D : Dilations G) (n q : ℕ) :=
  base (cycles e D n q).subtype

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem sub_cycle (C : Vec (cycles e D n q)) :
    sub e D n q C ∈ (cycles e D n q).baseChange ℂ := by
  rw [mem_base,sub,re_base,im_base]
  exact ⟨(re C).property,(im C).property⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem sub_onto (h : B' ∈ (cycles e D n q).baseChange ℂ) :
    ∃ C, sub e D n q C = B' := by
  obtain ⟨a,b⟩ := mem_base.mp h
  refine ⟨inc ⟨_,a⟩ + Complex.I • inc ⟨_,b⟩,?_⟩
  rw [map_add,map_smul,sub,base_inc,base_inc]
  exact expansion B'

theorem sub_project (R : Cohomology H n q M) (P : Gauge H n) (C : Vec (cycles e D n q)) :
    base (R.project P) (sub e D n q C) = base R.cls C := by
  change (base (R.project P)).comp (sub e D n q) C = _
  suffices (base (R.project P)).comp (sub e D n q) = base R.cls by rw [this]
  apply base_ext
  intro x
  rw [LinearMap.comp_apply,sub,base_inc,base_inc,base_inc]
  exact congrArg inc (R.project_on P x.property)

/-- Nonzero restriction to the homogeneous ideal. -/
def Restricted (R : Cohomology H n q M) (ρ : Dual ℂ (Vec V)) (l : Dual ℂ (Vec M)) :=
  ∃ B : Vec (cycles e D n q), con n (cov H ρ) (sub e D n q B) = 0 ∧ l (base R.cls B) ≠ 0

/-- Nonzero product with the given horizontal class. -/
def Multiplied (R : Cohomology H n q M) (ρ : Dual ℂ (Vec V)) (l : Dual ℂ (Vec M)) :=
  ∃ C : Vec (cycles e D (n+1) (q+1)), ∃ B : Vec (cycles e D n q),
    con (n+1) (cov H ρ) (sub e D _ _ C) = sub e D _ _ B ∧ l (base R.cls B) ≠ 0

def Criterion (K : ChamberC H ι) (μ : ι → ℝ) (ρ : Dual ℂ (Vec V)) (R : Cohomology H n q M)
    (S : Submodule ℂ (M →ₗ[ℝ] ℂ)) :=
  ∀ ⦃θ l⦄, row l ∈ S → K.High R θ l →
    (NoHigherC K μ n q (q • μ - θ) ∧ Restricted R ρ l) ∨ Multiplied R ρ l

end SymbolComplex

end QINilpotent.PaperII
