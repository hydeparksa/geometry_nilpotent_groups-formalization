module

public import QINilpotent.PaperII.ShortRoot.Entries

/-! Pass the triangular commutator rule to any transpose-compatible representation. Differentiating equivariance gives the infinitesimal skew action used for positivity. -/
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

variable {I J : Type*} [Fintype I] [Fintype J] {m : J → V →L[ℝ] V}
    {b : OrthonormalBasis I ℝ U} {r : I → ℕ} {l : ℕ}

theorem triangle (a : Axes M T m) (b : OrthonormalBasis I ℝ U)
    (h : ∀ i, 0 < r i ∧ b i ∈ d.band (r i)) (ρ : Rep M W) :
    Exterior.Triangle b d.bracket (d.X ρ) (d.R ρ) r
      (fun i => (ρ.d (sharp T (r i • α)).val).toLinearMap)
      (fun j => d.ad (m j)) (fun j => (ρ.d (m j)).toLinearMap) := by
  refine ⟨d.compatible ρ,d.adj ρ,?_,?_⟩
  · intro j x y
    change ⟪ρ.d (m j) x,y⟫ = -⟪x,ρ.d (m j) y⟫
    rw [← ContinuousLinearMap.adjoint_inner_right,← ρ.d_adj,
      (d.closed.skew_iff.mp (a.mem j).2).2,map_neg,neg_apply,inner_neg_right]
  intro j i hi z
  have t := congrArg (fun A => ρ.d A z)
    (d.entries a b (h j).2 (h i).2 (h j).1 hi)
  have s (F : J → W →L[ℝ] W) : (∑ l, F l) z = ∑ l, F l z :=
    map_sum (ContinuousLinearMap.apply ℝ W z) F Finset.univ
  rw [map_sub,ρ.d_br d.closed (d.upper _) (d.alg_mem _)] at t
  simp only [map_sub,map_sum,map_smul,sub_apply,s,smul_apply,br_eq] at t
  exact t

variable [FiniteDimensional ℝ U]

theorem infinitesimal (a : A ∈ skewCentraliser M T)
    (h : ∀ B ∈ operators (Mstar M D), ∀ r, ρ.act B (f r) = f (d.change B ∘ r)) (v : Fin k → U) :
    ρ.d A (f v) = ∑ j, f (Function.update v j (d.ad A (v j))) := by
  let g (t : ℝ) := d.change (flow A t) ∘ v
  let s (j : Fin k) := d.ad A (v j)
  let F : ContinuousMultilinearMap ℝ (fun _ : Fin k => U) W :=
    ⟨f.toMultilinearMap,multi_cont _⟩
  have p : HasDerivAt g s 0 := hasDerivAt_pi.mpr fun j => d.change_deriv a (v j)
  have e : g 0 = v := by funext j; simp [g,flow_unit,d.change_one]
  have t := (F.hasFDerivAt (g 0)).comp_hasDerivAt 0 p
  rw [e,ContinuousMultilinearMap.linearDeriv_apply] at t
  apply (Detection.vector_deriv ρ A (f v)).unique
  apply t.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  exact h _ (connected_chamber d.closed D (connected_flow d.closed ⟨A,a⟩ t)) v

end Parameters

end QINilpotent.PaperII.Short
