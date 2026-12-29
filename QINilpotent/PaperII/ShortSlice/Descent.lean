module

public import QINilpotent.PaperII.ShortSlice.Weights

/-! Orthogonal contraction on the full lowering algebra preserves the equivariance and total weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}


namespace Parameters
variable (d : Parameters M D α U)

variable {I F E : Type*} [Fintype I] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup E] [Module ℝ E]

theorem resolution (a : A ∈ operators (Mstar M D)) (b : OrthonormalBasis I ℝ U) (x : U) :
    ∑ i, ⟪d.change A (b i),x⟫ • d.change A (b i) = x := by
  obtain ⟨y,rfl⟩ : ∃ y, d.change A y = x := by
    refine ⟨d.change (A†) x,?_⟩
    simpa only [ContinuousLinearMap.adjoint_adjoint] using d.inverse (adj_Mstar a) x
  simp_rw [d.isometry a,← map_smul]
  rw [← map_sum,b.sum_repr']

theorem trace (a : A ∈ operators (Mstar M D)) (b : OrthonormalBasis I ℝ U)
    (F₁ : U →ₗ[ℝ] E →ₗ[ℝ] F) (F₂ : U →ₗ[ℝ] E) :
    ∑ i, F₁ (d.change A (b i)) (F₂ (d.change A (b i))) = ∑ i, F₁ (b i) (F₂ (b i)) := by
  calc
    _ = ∑ i, ∑ j, ⟪b j,d.change A (b i)⟫ • F₁ (d.change A (b i)) (F₂ (b j)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← map_smul]
      rw [← map_sum,← map_sum,b.sum_repr']
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have eq := congrArg (fun u => F₁ u (F₂ (b j))) (d.resolution a b (b j))
      simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
        real_inner_comm _ (b j)] using eq


theorem descend (b : OrthonormalBasis I ℝ U) {r : I → ℕ}
    (a : ∀ i, 0 < r i ∧ b i ∈ d.band (r i)) (k : ℕ) (g : Alt U W (k+1))
    (h : g ∈ d.space ρ ν (k+1)) :
    down b (d.X ρ) k g ∈ d.space ρ ν k := by
  constructor
  · intro l v q
    rw [down_apply]
    apply Submodule.sum_mem
    intro i _
    have j : ∀ t, Matrix.vecCons (b i) v t ∈ d.band (Matrix.vecCons (r i) l t) := by
      intro t
      cases t using Fin.cases with
      | zero => exact (a i).2
      | succ t => exact q t
    have e := Rep.shift d.torus d.closed (d.mem_band.mp (a i).2) (h.1 _ _ j)
    rw [Fin.sum_univ_succ,Matrix.cons_val_zero,add_comm (r i),add_smul,← add_assoc,
      add_neg_cancel_right] at e
    exact e
  intro A ha v
  change ρ.act A _ = _
  rw [down_apply,down_apply,map_sum]
  let F₂ := (Koszul.value (d.change A ∘ v)).comp g.curryLeft
  apply Eq.trans _ (d.trace ha b (d.X ρ) F₂)
  apply Finset.sum_congr rfl
  intro i _
  rw [← d.X_change ρ ha]
  have e : d.change A ∘ Matrix.vecCons (b i) v =
      Matrix.vecCons (d.change A (b i)) (d.change A ∘ v) := by
    funext j
    cases j using Fin.cases <;> rfl
  exact congrArg (d.X ρ (d.change A (b i))) ((h.2 A ha _).trans (congrArg g e))

end Parameters

end QINilpotent.PaperII.Short
