module

public import QINilpotent.PaperI.LoopProjection.Potential

/-! An additive first row on the relative displacement costs the product of the two exponents. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {A W : Type*} [Group A] [MetricSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {a : ExpChart A W} {σ : DyadicLaw A} {b : ℝ} {P : A →* A}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] W} {δ : Dilations A} {c : ℕ} (H : Stratified a δ i c) (v : Basis Bool ℝ V)
    (l : Letters σ a (fun j => i (v j)) (travel b)) (π : Projection a (fun j => i (v j)) P)
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {r : A →* G}
    (space : ∀ t : ℝ, r (a.exp (t • i (v true))) = e.exp (t • X))
    (time : ∀ t : ℝ, r (a.exp (t • i (v false))) = e.exp (t • Y))
variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action A (Hilbert μ)}
    {R : Potential S T} {q : G → ℝ≥0∞ → ℝ} {u d : ℝ} {z : Dual ℝ U}
    (rows : ∀ g p, size p (R.row z g) = q (r g) p)

include H l π space rows

theorem projected_row (ray : RayPower e q X u) :
    BoxCost u (sample σ ((π.project R).row z)) := by
  intro B hB
  obtain ⟨k,hk⟩ := steps_compact_box H v hB
  obtain ⟨K,hK,hh⟩ := ray
  have hn : 1 ≤ (↑k:ℝ)+1 := by simp
  refine ⟨_,hK.scale (by positivity : 0 ≤ ((↑k:ℝ)+1)^u),fun n g hg =>
    ⟨((π.project R).regular z).all _,fun p hp ht => ?_⟩⟩
  obtain ⟨t,ht',he⟩ := projected_word l π space n (hk hg)
  rw [sample,π.row,Function.comp_apply,rows,he]
  have hs : |t| ≤ (↑k+1) * (2^n:ℝ) := ht'.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hi := hh _ (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (by norm_num))) t hs p hp ht
  rw [Real.mul_rpow (by positivity) (by positivity)] at hi
  exact hi.trans_eq (by ring)

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    (hX : X ∈ N) (hY : Y ∈ derived e N)
    (len : Length J q) (rel : Relative e X Y b d) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (h : PowerOn J q u)
    (into : ∀ g, r g ∈ J)

include time C m hX hY len rel hd hu h into
theorem difference_row :
    BoxCost (d*u) (sample σ (fun g => R.row z g - (π.project R).row z g)) := by
  intro B hB
  obtain ⟨k,hk⟩ := steps_compact_box H v hB
  obtain ⟨K,hK,hh⟩ := displacement_cost l π space time C m hX hY len rel hd hu h into k
  refine ⟨K,hK,fun n g hg => ?_⟩
  let y := σ.act (n:ℤ) g
  have he : R.row z y - (π.project R).row z y = S.T (P y) (R.row z ((P y)⁻¹*y)) := by
    rw [π.row,Function.comp_apply,sub_eq_iff_eq_add',← R.row_add z,mul_inv_cancel_left]
  change Bound _ (R.row z y - _)
  rw [he]
  refine ⟨R.P.all _ ((R.regular z).all _),fun p hp ht => ?_⟩
  rw [R.P.size_eq,rows,map_mul,map_inv]
  exact hh n g (hk hg) p hp ht

end QINilpotent.PaperI.Loops
