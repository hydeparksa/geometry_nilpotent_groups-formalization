module

public import QINilpotent.PaperI.BallCoordinates.Compact

/-! Every normalised weight remains bounded when paths of equal length are concatenated. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}

theorem combine_bound {i : ℕ} {R K : ℝ} (hR : 0 ≤ R) (hK : K ≤ R) (h : i = 0 → K = 0)
    {x y : L} {t : ℝ} (hx : ‖P.pr i x‖ ≤ R) (hy : ‖P.pr i y‖ ≤ R)
    (hc : ‖P.cross i t (P.head i x) (P.head i y)‖ ≤ K) :
    ‖P.pr i (P.dil (1/2) (P.prod t x y))‖ ≤ R := by
  rw [P.pr_dil,P.triangular,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hx hy)) hc)
  rcases Nat.eq_zero_or_pos i with hi|hi
  · rw [h hi] at he
    rw [hi,zero_add,pow_one]
    rw [hi] at he
    linarith
  · refine (mul_le_mul (factor_small i hi) he (norm_nonneg _) (by norm_num)).trans ?_
    linarith

theorem next_bound (hb : IsCompact B) {i : ℕ} {R : ℝ}
    (prev : ∀ n : ℕ, ∀ g ∈ B^(2^n), ‖P.head i (P.normal n g)‖ ≤ R) :
    ∃ M, ∀ n : ℕ, ∀ g ∈ B^(2^n), ‖P.pr i (P.normal n g)‖ ≤ M := by
  obtain ⟨K,k,z,hk⟩ := P.cross_bound i R
  obtain ⟨T,ht⟩ := P.initial_bound i hb
  refine ⟨max T K,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,pow_one]
    exact fun g hg => le_max_of_le_left (ht g hg)
  | succ n ih =>
    intro g hg
    rw [pow_succ,mul_two,pow_add] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hg
    rw [P.normal_step]
    exact P.combine_bound (le_max_of_le_right k) (le_max_right _ _) z
      (ih x hx) (ih y hy) (hk _ _ _ (prev n x hx) (prev n y hy))

end Split

end QINilpotent.PaperI.Scaling
