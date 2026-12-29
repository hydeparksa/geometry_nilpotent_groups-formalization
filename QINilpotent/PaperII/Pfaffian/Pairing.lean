module

public import QINilpotent.PaperII.Pfaffian.Test

/-! Conditions on a symmetric pairing in the omitted model layer. The sum of squares in the highest space has precisely these transformation rules. -/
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
namespace Tower
variable {R : Tower H P m}
    {f : Frame P U r} {d : Data (fullGroup H.horizontal) Y α U}
    {h : Summit (fullGroup H.horizontal) Y μ x} {g : μ (coroot α) = r}

structure Highest (f : Frame P U r) (m : ℕ) (Q : LinearMap.BilinForm ℝ E) (t : ℝ) : Prop where
  positive : 0 < t
  symmetric : ∀ a b, Q a b = Q b a
  zero : ∀ u a, a ∈ P.part ((m:ℤ)+2) → ∀ b, Q ⁅f.F u,a⁆ b = 0
  weight : ∀ u, ‖u‖ = 1 → ∀ a, a ∈ P.part ((m:ℤ)+2) → ∀ b,
    Q ⁅⁅f.R u,f.F u⁆,a⁆ b = t * Q a b

def Invariant (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (μ : T →ₗ[ℝ] ℝ) (Q : LinearMap.BilinForm ℝ E) :=
  ∀ X, Based (fullGroup H.horizontal) Y μ α X → ∃ A : E →ₗ⁅ℝ⁆ E, A f.p = f.p ∧
    (∀ u, A (f.F u) = f.F (d.change X u)) ∧ ∀ a b, Q (A a) (A b) = Q a b

theorem test {Q : LinearMap.BilinForm ℝ E} (l : R.On f d h g)
    (z : Highest f m Q t) (k : Invariant f d μ Q) (w : R.Detected Q z.symmetric) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨C,c,j,n⟩ := w
  obtain ⟨W,ng,ip,fd,⟨M⟩⟩ := model_exists d.polar
  refine d.form_test h (n := 3) _ (R.closed_square Q z.symmetric) (even_two_mul _) c j n
    (mul_pos (by norm_num : (0:ℝ) < 2) z.positive) ?_ ?_ ?_
  · intro B
    obtain ⟨w,a⟩ := d.parameter
    have e : R.Scales Q (M.infinitesimal (coroot α).val) t := by
      intro u v b
      rw [l.height M a]
      exact z.weight _ a _ (R.part u v) _
    have eq := R.square_flow Q z.symmetric M (d.torus.le (coroot α).property) e 1 B
    rwa [one_mul] at eq
  · intro X p B
    obtain ⟨A,a,b,r⟩ := k X p
    have q := R.square_push Q z.symmetric (extend H X) 1
      (fun x y z w => by rw [l.compact p A a b,l.compact p A a b,r,one_mul]) B
    rwa [one_mul] at q
  intro u s B
  have e : R.Scales Q (M.infinitesimal (d.lower u)) 0 := by
    intro x y b
    rw [l.low,zero_mul]
    exact z.zero _ _ (R.part x y) _
  have eq := R.square_flow Q z.symmetric M (d.member u).1 e s B
  rwa [mul_zero,mul_zero,Real.exp_zero,one_mul] at eq

end Tower

end QINilpotent.PaperII.RankOne
