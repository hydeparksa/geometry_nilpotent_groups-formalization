module

public import QINilpotent.PaperII.RankOne.Contraction
public import QINilpotent.PaperII.RankOne.Infinitesimal

/-! Both differentials preserve equivariance and total weight. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}

namespace Data
variable (d : Data M D α U)
variable {I : Type*} [Fintype I]

theorem descend (b : OrthonormalBasis I ℝ U) (k : ℕ) (g : Alt U W (k+1))
    (h : g ∈ d.space ρ ν (k+1)) :
    down b (d.X ρ) k g ∈ d.space ρ ν k := by
  constructor
  · intro r
    rw [down_apply]
    apply Submodule.sum_mem
    intro i _
    have a := Rep.shift d.torus d.closed (d.member (b i)) (h.1 (Matrix.vecCons (b i) r))
    rw [succ_nsmul,← add_assoc,add_neg_cancel_right] at a
    exact a
  intro A a r
  change ρ.act A _ = _
  rw [down_apply,down_apply,map_sum]
  let F₂ := (Koszul.value (d.change A ∘ r)).comp g.curryLeft
  apply Eq.trans _ (d.trace a b (d.X ρ) F₂)
  apply Finset.sum_congr rfl
  intro i _
  rw [← d.X_change ρ a]
  have e : d.change A ∘ Matrix.vecCons (b i) r =
      Matrix.vecCons (d.change A (b i)) (d.change A ∘ r) := by
    funext j
    cases j using Fin.cases <;> rfl
  exact congrArg (d.X ρ (d.change A (b i))) ((h.2 A a _).trans (congrArg g e))

theorem ascend (k : ℕ) (g : Alt U W k) (h : g ∈ d.space ρ ν k) :
    up (d.R ρ) k g ∈ d.space ρ ν (k+1) := by
  constructor
  · intro r
    rw [up_apply]
    apply Submodule.sum_mem
    intro j _
    rw [← Int.cast_smul_eq_zsmul ℝ]
    apply Submodule.smul_mem
    have a := Rep.shift d.torus d.closed (d.upper (r j)) (h.1 (j.removeNth r))
    rw [succ_nsmul,← add_assoc]
    exact a
  intro A a r
  change ρ.act A _ = _
  rw [up_apply,up_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,← d.R_change ρ a]
  exact congrArg (fun w => (-1:ℤ)^j.val • d.R ρ (d.change A (r j)) w)
    (h.2 A a (j.removeNth r))

theorem slice [FiniteDimensional ℝ U] (ρ : Rep M W) (p : 0 < ν (coroot α))
    (b : OrthonormalBasis I ℝ U) :
    Slice b (d.X ρ) (d.R ρ) (d.space ρ ν) := by
  refine ⟨d.commute ρ,d.adj ρ,d.descend b,d.ascend,?_⟩
  intro k f h
  refine ⟨_,?_,d.mixed h⟩
  rw [LinearMap.add_apply,LinearMap.smul_apply,coroot_value d.ne,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul]
  positivity

end Data

end QINilpotent.PaperII.RankOne
