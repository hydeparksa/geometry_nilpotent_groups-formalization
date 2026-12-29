module

public import QINilpotent.PaperI.MovingError.Paths

/-! Cut off one unit of word length at a time and telescope. In normal coordinates this loses only one power of the radius. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {S Q} {A : ℝ} {x y : List V → M} 

omit [NormedSpace ℝ M] [FiniteDimensional ℝ M] in
theorem walk {f : List V → M} {r : ℝ} (hr : 1 ≤ r) {B : ℝ} (hb : 0 ≤ B)
    (step : ∀ {w u v}, Division S w u v → wordCost u ≤ r → wordCost v ≤ 1 →
      dist (f w) (f u) ≤ B) {w : List V} (hw : wordCost w ≤ r) :
    dist (f w) (f []) ≤ 2*r*B := by
  have aux (k : ℕ) (u : List V) (hu : wordCost u ≤ r)
      (hk : wordCost u ≤ (k:ℝ)+1) : dist (f u) (f []) ≤ ((k:ℝ)+1)*B := by
    induction k generalizing u with
    | zero =>
      have div : Division S u [] u := by
        refine ⟨by simp [wordPoint],?_⟩
        intros
        simp [wordPoint,travel]
      simpa using step div (by simpa only [wordCost] using zero_le_one.trans hr) (by simpa using hk)
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      obtain ⟨u₁,u₂,div,h₁,h₂⟩ := divide_at S u (max 0 (wordCost u - 1))
        (le_max_left _ _) (max_le (cost_nonneg u) (by linarith))
      have ht : wordCost u₁ ≤ r := by rw [h₁]; exact max_le (by linarith) (by linarith)
      rw [Nat.cast_succ] at hk
      have ha := ih u₁ ht (by rw [h₁]; exact max_le (by positivity) (by linarith))
      have he := step div ht (by rw [h₂]; linarith [le_max_right (0:ℝ) (wordCost u - 1)])
      rw [add_comm]
      exact (dist_triangle _ _ _).trans (add_le_add he ha)
  exact (aux ⌊r⌋₊ w hw (hw.trans (Nat.lt_floor_add_one _).le)).trans
    (mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (zero_le_one.trans hr)]) hb)

theorem telescope (S : Stratified a δ i n) (Q : Split D) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {x y : List V → M}, Coupled Q S A x y → ∀ r : ℝ, 1 ≤ r →
      ∀ w, wordCost w ≤ r → ‖Q.dil r⁻¹ (x w) - Q.dil r⁻¹ (y w)‖ ≤ B/r := by
  obtain ⟨C,hC,h⟩ := error_constants Q A
  obtain ⟨D₀,hD,b⟩ := rel_recover Q (gauge_compact Q (2*A))
  refine ⟨D₀*(2*C),by positivity,?_⟩
  intro x y g r hr w hw
  have pos := zero_lt_one.trans_le hr
  let f (z : List V) := relative Q (Q.dil r⁻¹ (x z),Q.dil r⁻¹ (y z))
  have step {z u v} (div : Division S z u v) (hu : wordCost u ≤ r) (hv : wordCost v ≤ 1) :
      dist (f z) (f u) ≤ C*(r⁻¹)^2 := by
    obtain ⟨a,b,hx,hy,ha,hb,eq⟩ := g.cut div
    have le : A * (wordCost v + 1) ≤ 2*A := by nlinarith [g.pos]
    obtain ⟨xu,yu⟩ := g.scaled hr hu
    have est := h _ _ _ _ xu yu (ha.trans le) (hb.trans le) eq r⁻¹
      ⟨(inv_pos.mpr pos).le,inv_le_one_of_one_le₀ hr⟩
    simp only [f,hx,hy,← Q.prod_scale (inv_ne_zero pos.ne'),Q.graded]
    exact est
  have hh := walk (S := S) (f := f) hr (show 0 ≤ C*(r⁻¹)^2 by positivity) step hw
  have z : f [] = 0 := by simp [f,g.start.1,g.start.2,relative]
  rw [z,dist_zero_right] at hh
  obtain ⟨xu,yu⟩ := g.scaled hr hw
  refine (b _ xu _ yu).trans ((mul_le_mul_of_nonneg_left hh hD).trans_eq ?_)
  field_simp

end QINilpotent.PaperI.Moving
