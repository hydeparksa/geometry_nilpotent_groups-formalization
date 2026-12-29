module

public import QINilpotent.PaperI.BoxPolynomial.Remainder

/-! On each dilation orbit the discrete growth bound holds after a fixed shift of the index. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
variable {ρ B : ℝ} {g : G → ℝ}

omit [IsTopologicalGroup G] in
theorem radial_growth (D : Dilations G) (hp : 0 < ρ)
    (bound : ∀ (j : ℕ) {y : G}, dist 1 y ≤ ρ*8^j → ‖g y‖ ≤ B*32^j) (x : G) :
    ∃ K : ℝ, ∀ j : ℕ, ‖g (D.δ (8^j) x)‖ ≤ K*32^j := by
  have large : Tendsto (fun j : ℕ => ρ * 8^j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 8)).const_mul_atTop hp
  obtain ⟨k,hk⟩ := (large.eventually (eventually_ge_atTop (dist 1 x))).exists
  refine ⟨B*32^k,fun j => ?_⟩
  have hs := D.scale (by positivity : 0 < (8:ℝ)^j) 1 x
  rw [map_one] at hs
  have d : dist 1 (D.δ (8^j) x) ≤ ρ*8^(k+j) := by
    rw [hs,pow_add,mul_comm ((8:ℝ)^k),mul_left_comm]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  exact (bound _ d).trans_eq (by rw [pow_add,mul_assoc])

include H in
theorem dilation_one (x : L) : D.linear e 1 x = x := by
  induction x using H.layer_induction with
  | zero => rw [map_zero]
  | add x y a b => rw [map_add,a,b]
  | mem j x hx => rw [H.weight hx zero_lt_one,one_pow,one_smul]

end QINilpotent.PaperI.Geometry
