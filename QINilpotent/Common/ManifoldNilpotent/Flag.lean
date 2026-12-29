module

public import QINilpotent.Common.ManifoldNilpotent.Constant
public import Mathlib.Analysis.Normed.Group.Quotient

/-! A descending flag for the infinitesimal action is a descending flag for all adjoint differences. Starting at the bottom, each step uses only the invariance obtained at the previous step. -/
@[expose] public section
namespace QINilpotent.SmoothExp.Origin
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (o : Origin E G) [FiniteDimensional ℝ E] [PreconnectedSpace G]

theorem on_quotient (P : Submodule ℝ E) (m : ∀ g, ∀ x ∈ P, o.adj g x ∈ P)
    (x : E) (d : ∀ v, o.infinitesimal x v ∈ P) (g : G) : o.adj g x - x ∈ P := by
  have : IsClosed (P : Set E) := P.isClosed_of_finiteDimensional
  let f (z : G) := P.mkQL (o.adj z x)
  have ss : IsLocallyConstant f := by
    apply o.constant
    intro k
    have a : (P.mkQL.comp (o.adj k)).comp (o.infinitesimal x) = 0 := by
      ext v
      exact (Submodule.Quotient.mk_eq_zero P).mpr (m k _ (d v))
    rw [← a]
    have b := (P.mkQL.comp (o.adj k)).hasFDerivAt.comp 0 (o.infinitesimal_has x)
    simpa [f,o.adj_mul,Function.comp_def] using b
  have q := ss.apply_eq_of_preconnectedSpace g 1
  apply (Submodule.Quotient.mk_eq_zero P).mp
  change P.mkQL (o.adj g x - x) = 0
  rw [map_sub,sub_eq_zero]
  simpa [f,o.adj_one] using q

theorem lowers {n : ℕ} (W : ℕ → Submodule ℝ E) (nest : Antitone W) (base : W n = ⊥)
    (d : ∀ j, ∀ x ∈ W j, ∀ v, o.infinitesimal x v ∈ W (j+1)) :
    ∀ j ≤ n, ∀ g : G, ∀ x ∈ W j, o.adj g x - x ∈ W (j+1) := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro g x hx
    rw [base,Submodule.mem_bot] at hx
    simp [hx]
  | of_succ j _ ih =>
    intro g x hx
    refine o.on_quotient (W (j+1)) ?_ x (d j x hx) g
    intro k y hy
    exact (W (j+1)).sub_mem_iff_left hy |>.mp
      (nest (Nat.le_succ _) (ih k y hy))

theorem unipotent_of_flag {n : ℕ} (W : ℕ → Submodule ℝ E) (top : W 0 = ⊤)
    (nest : Antitone W) (base : W n = ⊥)
    (d : ∀ j, ∀ x ∈ W j, ∀ v, o.infinitesimal x v ∈ W (j+1)) (g : G) :
    (o.adj g - 1)^n = 0 := by
  ext x
  have a (k) (b : k ≤ n) : ((o.adj g - 1)^k) x ∈ W k := by
    induction k with
    | zero => rw [top]; exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ']
      exact o.lowers W nest base d k (by omega) g _ (ih (by omega))
  exact (Submodule.mem_bot ℝ).mp (base ▸ a n le_rfl)

end QINilpotent.SmoothExp.Origin
