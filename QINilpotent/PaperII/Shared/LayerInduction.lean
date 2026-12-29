module

public import QINilpotent.PaperII.Shared.Grading

/-! Descending induction in red:shift. We first prove the induction
for a closed subgroup K. The application takes K to be the subgroup on
which both translations have already been identified. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

open Metric
variable [IsIsometricSMul G G] [IsTopologicalGroup G] {T : Triangular e}
    (M : Grading T D) {I N : Subgroup G} [I.Normal] {v : L} {p : ℕ}

namespace Grading

omit [IsIsometricSMul G G] [IsTopologicalGroup G] in
include M in
theorem ad_mem (a : L) (hv : v ∈ T.stage p) : T.ad a v ∈ T.stage p := by
  have h := (T.raise (show a ∈ T.stage 0 by rw [T.start]; exact Submodule.mem_top) hv).2
  simpa only [sub_add_cancel] using (T.stage p).add_mem (M.nested p h) hv

include M in
/-- Commuting past an arbitrary element introduces only factors
controlled at the next stage. This also holds for every conjugate of
the commutator, even when N itself need not be normal. -/
theorem swap_core (ci : IsClosed (I : Set G)) (cn : IsClosed (N : Set G))
    (deep : ∀ w ∈ T.stage (p+1), inLie e I w → inLie e N w)
    (hv : v ∈ T.stage p) (hi : inLie e I v) (x : G) :
    swapFactor x (e.exp v) ∈ N.normalCore := by
  obtain ⟨a,ha⟩ := e.exp.surjective x⁻¹
  let d := T.ad a v - v
  have hd : d ∈ T.stage (p+1) :=
    (T.raise (show a ∈ T.stage 0 by rw [T.start]; exact Submodule.mem_top) hv).2
  have di : inLie e I d := (hi.ad T a).sub hi ci
  let f (z : G) := infDist z (N : Set G)
  have inv : invisible e f d := by
    intro r y z
    obtain ⟨w,rfl⟩ := e.exp.surjective y
    have mem := deep _ (M.ad_mem w hd) (di.ad T w) r
    rw [← map_smul,← T.conj] at mem
    simpa [f,mul_assoc] using infDist_left mem (e.exp w*z)
  intro y
  have eq := discard_vector e (f := f) (lipschitz_infDist_pt _).continuous v d inv
    (y * (e.exp v)⁻¹) y⁻¹
  have ident : v+d = T.ad a v := add_sub_cancel _ _
  rw [ident,← T.conj,ha,inv_inv] at eq
  have conv : y * (e.exp v)⁻¹ * (x⁻¹ * e.exp v * x) * y⁻¹ =
      y * swapFactor x (e.exp v) * y⁻¹ := by unfold swapFactor; group
  rw [conv,inv_mul_cancel_right,mul_inv_cancel] at eq
  exact (cn.mem_iff_infDist_zero ⟨1,N.one_mem⟩).mpr
    (eq.trans (infDist_zero_of_mem N.one_mem))

include M in
theorem induction (ci : IsClosed (I : Set G)) (cn : IsClosed (N : Set G))
    (scale : ∀ r : ℝ, 0 < r → ∀ g ∈ I, D.δ r g ∈ I)
    (step : ∀ i : ℕ, 1 ≤ i → ∀ a ∈ T.stage i, M.pure i a → inLie e I a →
      (∀ t : ℝ, ∀ x : G, swapFactor x (e.exp (t • a)) ∈ N) → inLie e N a)
    (hp : 1 ≤ p) (hv : v ∈ T.stage p) (hi : inLie e I v) : inLie e N v := by
  by_cases depth : p ≤ T.depth
  · induction depth using Nat.decreasingInduction generalizing v with
    | self =>
      rw [T.stop] at hv
      have zero : v = 0 := hv
      intro t
      simp [zero,e.zero]
    | of_succ p lt ih =>
      have deep : ∀ w ∈ T.stage (p+1), inLie e I w → inLie e N w :=
        fun _ hw h => ih (Nat.le_succ_of_le hp) hw h
      obtain ⟨a,ha,mem,ia,ht,it⟩ := M.split_invariant lt.le hv hi ci scale
      have head := step p hp a mem ha ia (fun t x =>
        N.normalCore_le (M.swap_core ci cn deep ((T.stage p).smul_mem t mem) (ia.smul t) x))
      simpa only [add_sub_cancel] using head.add (deep _ ht it) cn
  have anti : Antitone T.stage := antitone_nat_of_succ_le M.nested
  have mem := anti (le_of_not_ge depth) hv
  rw [T.stop] at mem
  have zero : v = 0 := mem
  intro t
  simp [zero,e.zero]

end Grading
end QINilpotent.PaperII
