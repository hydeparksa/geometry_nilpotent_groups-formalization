module

public import QINilpotent.PaperII.Detection.Fixed

/-! Reduction of the second hypothesis of red:test to the first.
Only right translates are needed. The argument works in any direction
of the derived algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

def Detects (ρ : Rep G W) (H : Subgroup (V ≃ₗ[ℝ] V)) : Prop :=
  ∃ u, Fixed ρ H u ∧ ∃ X ∈ derived (alg G), ρ.d X u ≠ 0

def PositiveGrowth (ρ : Rep G W) (H : Subgroup (V ≃ₗ[ℝ] V)) (w : W) (ℓ : Dual ℝ W) : Prop :=
  (∀ A ∈ operators H, 0 ≤ ℓ (ρ.act A w)) ∧ ∃ X ∈ derived (alg G),
    ∀ b : ℝ, ∃ t : ℝ, 0 ≤ t ∧ b < ℓ (ρ.act (flow X t) w)

theorem PositiveGrowth.detects {ρ : Rep G W} {w : W} {ℓ : Dual ℝ W}
    (h : PositiveGrowth ρ H w ℓ) (hg : ClosedGroup G) (i : Intermediate G H) : Detects ρ H := by
  obtain ⟨u,fix,dom⟩ := fixed_dominating ρ i w
  obtain ⟨p,X,x,e⟩ := h
  refine ⟨u,fix,X,x,?_⟩
  intro z
  have a := (closed_alg hg).ideal.le x
  obtain ⟨t,_,b⟩ := e (ℓ u)
  have f := i.includes (hg.line_principal a t)
  have k : operators (K H) ⊆ operators H := Set.image_mono (K_le _)
  have q : operators H ⊆ operators G := Set.image_mono i.upper
  have d := dom (ℓ.comp (ρ.act (flow X t)).toLinearMap) (fun B m => by
    change 0 ≤ ℓ (ρ.act (flow X t) (ρ.act B w))
    rw [← ρ.product (q f) (q (k m))]
    exact p _ (operators_mul f (k m)))
  change ℓ (ρ.act (flow X t) w) ≤ ℓ (ρ.act (flow X t) u) at d
  rw [ρ.fixes hg a z] at d
  exact b.not_ge d

theorem growth_of_eigen {ρ : Rep G W} {w : W}
    (hg : ClosedGroup G) (x : X ∈ derived (alg G)) {r : ℝ} (pos : 0 < r)
    (eig : ρ.d X w = r • w) {ℓ : Dual ℝ W} (a : 0 < ℓ w)
    (p : ∀ A ∈ operators H, 0 ≤ ℓ (ρ.act A w)) : PositiveGrowth ρ H w ℓ := by
  refine ⟨p,X,x,fun b => ?_⟩
  let t := max (b / ℓ w) 0 / r
  refine ⟨t,div_nonneg (le_max_right _ _) pos.le,?_⟩
  rw [ρ.eigen hg ((closed_alg hg).ideal.le x) eig,map_smul,smul_eq_mul,← div_lt_iff₀ a]
  have eq : t*r = max (b / ℓ w) 0 := div_mul_cancel₀ _ pos.ne'
  exact lt_of_le_of_lt (eq.symm ▸ le_max_left _ _ : b / ℓ w ≤ t*r)
    (by linarith [Real.add_one_le_exp (t*r)])

end QINilpotent.PaperII.Detection
