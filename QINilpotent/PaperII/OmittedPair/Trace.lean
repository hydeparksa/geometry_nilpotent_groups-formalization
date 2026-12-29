module

public import QINilpotent.PaperII.Pfaffian.Vector
public import QINilpotent.PaperII.Pfaffian.Pairing

/-! The trace pairing with the opposite weight vectors gives a sum of squares. Its degree and vanishing properties follow from invariance of the trace. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {F : E →ₗ⁅ℝ⁆ E} {ξ : I → E}
namespace Tower
variable {f : Frame P U r} {d : Data (fullGroup H.horizontal) Y α U}
    {h : Summit (fullGroup H.horizontal) Y μ x} {g : μ (coroot α) = r}
variable (P)

noncomputable def traceForm (ξ : I → E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun a b => ∑ i, P.T (ξ i) a * P.T (ξ i) b)
    (by intros; simp only [map_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,smul_eq_mul,← mul_assoc,Finset.mul_sum])
    (by intros; simp only [map_add,mul_add,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,smul_eq_mul,Finset.mul_sum]; apply Finset.sum_congr rfl
        intro j _; ring)

theorem trace_apply (ξ : I → E) (x y : E) :
    traceForm P ξ x y = ∑ i, P.T (ξ i) x * P.T (ξ i) y := rfl

theorem trace_live {ξ : I → E} {i : I} (p : P.T (ξ i) a ≠ 0) : traceForm P ξ a a ≠ 0 := by
  rw [trace_apply]
  exact (Finset.sum_pos' (fun j _ => mul_self_nonneg (P.T (ξ j) a)) ⟨i,Finset.mem_univ _,mul_self_pos.mpr p⟩).ne'

theorem trace_highest (f : Frame P U r) (m : ℕ) (p : 0 < t)
    (l : ∀ u i, ⁅f.F u,ξ i⁆ = 0)
    (h : ∀ u, ‖u‖ = 1 → ∀ i, ⁅⁅f.R u,f.F u⁆,ξ i⁆ = (-t) • ξ i) :
    Highest f m (traceForm P ξ) t := by
  constructor
  · exact p
  · intro a b
    rw [trace_apply,trace_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro u a _ b
    rw [trace_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [P.skew,l,map_zero,LinearMap.zero_apply,neg_zero,zero_mul]
  intro u e a _ b
  rw [trace_apply,trace_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.skew,h u e i,map_smul,LinearMap.smul_apply,neg_smul,neg_neg,smul_eq_mul,mul_assoc]

end Tower

end QINilpotent.PaperII.RankOne
