module

public import QINilpotent.PaperII.Roots.Stationary

/-! Compact representatives. The maximiser criterion is stated with
exactly the variations still available under the constraint in red:ray. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

theorem Torus.maximiser (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (a : A ∈ operators (K G))
    (first : ∀ s, height D.val (flow (br D.val (rot A D.val)) s * A) ≤ height D.val A)
    (second : ∀ h : Normalises G T A, ∀ α ∈ roots G T, α D * α (h.onT D) < 0 →
      ∀ X ∈ rootSpace G T α, ∀ s, height D.val (flow (X-X†) s * A) ≤ height D.val A) :
    A ∈ operators (Mstar G D) := by
  have b : (rot A D.val)† = rot A D.val := by rw [rot_adj,t.sym D.property]
  have z : br D.val (rot A D.val) = 0 := by
    apply stationary b
    intro s
    rw [← height_turn (skew_br (t.sym D.property) b)]
    exact first s
  have n := t.normalises hg r a z
  apply n.of_chamber hg
  intro α q
  have d := mul_ne_zero (r _ q) (n.regular hg r _ q)
  refine lt_of_le_of_ne ?_ d.symm
  by_contra! h
  obtain ⟨X,x,u⟩ := mem_adjointWeights.mp q.1
  apply h.not_ge
  apply t.second_sign hg p x q.2 u
  intro s
  rw [n.onT_eq,← height_turn (skew_difference X)]
  exact second n α q h X x s

theorem Torus.maximiser_free (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (a : A ∈ operators (K G))
    (m : ∀ B ∈ principal (K G), height D.val (B*A) ≤ height D.val A) :
    A ∈ operators (Mstar G D) := by
  apply t.maximiser hg p r a
  · intro s
    have d := t.le D.property
    exact m _ (hg.skew_principal (hg.bracket d (rot_alg hg a d))
      (skew_br (t.sym D.property) (by rw [rot_adj,t.sym D.property])) s)
  · intro _ _ _ _ X x s
    exact m _ (hg.skew_principal ((alg G).sub_mem x.1 (adj_alg hg p x.1))
      (skew_difference X) s)

theorem Torus.representative (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (a : A ∈ operators (K G)) :
    ∃ B ∈ principal (K G), B*A ∈ operators (Mstar G D) := by
  have c := (height_cont D.val).comp (continuous_id.mul_const A)
  obtain ⟨B,hB,m⟩ := hg.compact_principal.exists_isMaxOn ⟨1,principal_one _⟩ c.continuousOn
  refine ⟨B,hB,t.maximiser_free hg p r (operators_mul (principal_sub _ hB) a) ?_⟩
  intro C hC
  rw [← mul_assoc]
  exact m (principal_mul hC hB)

end QINilpotent.PaperII.Roots
