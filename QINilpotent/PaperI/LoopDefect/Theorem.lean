module

public import QINilpotent.PaperI.LoopDefect.Products
public import QINilpotent.PaperI.AreaWeighted.Multipliers

/-! Defect estimates require the indicated marked rows and the second-coordinate pair sums, on two boxes. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable {V τ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
    [Fintype τ] (v : Basis τ ℝ V) {m : τ → U} {a : τ → ℝ} {σ : DyadicLaw G}
    (l : Letters σ e (fun j => i (v j)) a)
variable (k : Marking R e (fun j => i (v j)) m)
variable {d u : ℝ} {C : Set (G × G)} {c : Coordinates T ι}
    {p : ι → ℝ} (m₀ : Measured σ R c p) (x : U)

omit [IsTopologicalGroup G] in
theorem second_defect (R : Potential S T) (x : U) (g y : G) :
    ⇑(Returns.defect S (R.second x).field g y) =ᵐ[μ] fun ω =>
      T.T x (R.f g ω) (R.x y) + (1/2 : ℝ) * T.T x (R.f g ω) (R.f y (R.P.shift g ω)) := by
  let f := (R.second x).field
  unfold Returns.defect
  filter_upwards [Lp.coeFn_sub (f (g*y) - f g) (S.T g (f y)),Lp.coeFn_sub (f (g*y)) (f g),
    (R.second x).ae (g*y),(R.second x).ae g,shifted_ae R.P ((R.second x).ae y) g,
    R.rebase x g y] with ω ho hp hz hf hh hr
  rw [ho,Pi.sub_apply,hp,Pi.sub_apply,hz,hf,hh,hr,map_add,map_smul,smul_eq_mul]
  ring

variable (marks : ∀ j, BoxCost (d-a j) (sample σ (R.row ((T.T x).flip (m j)))))
include H l k marks

theorem marked_cost (hc : IsCompact C) :
    ScalarCost μ C d (fun n z ω => T.T x (lhs σ R n z ω) (R.x (σ.act n z.2))) := by
  simp only [k.scaled H v l,_root_.map_sum,map_smul,smul_eq_mul]
  refine ScalarCost.sum Finset.univ fun j _ => ?_
  have hi := (left_box (marks j) hc).multiplier hc ((coord_continuous H v j).comp continuous_snd) (a j)
  exact hi.raise (le_of_eq (sub_add_cancel d (a j)))

include m₀ in
theorem defect_cost (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j ≤ d) :
    Returns.DefectCost σ S (R.second x).field d := by
  intro B hB
  refine ((marked_cost H v l k x marks hB).add
    ((m₀.product x hB pair).scale (1/2))).cost ?_
  exact fun _ _ _ => second_defect R x _ _

end QINilpotent.PaperI.Loops
