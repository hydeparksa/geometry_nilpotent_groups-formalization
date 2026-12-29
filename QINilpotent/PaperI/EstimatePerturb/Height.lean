module

public import QINilpotent.PaperI.AreaWeak.Decay

/-! Heights add under rescaling and commute with all constant
operators on tests. In particular every differential polynomial in the
unit derivatives commutes with the rescaling. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric

open Areas Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α β γ : Type*}

noncomputable def heightMap (e : ExpChart G L) (μ : Measure Ω) (h : ℝ) :
    End ℝ (Family e μ) where
  toFun := atHeight h
  map_add' u v := funext fun n => smul_add _ (u n) (v n)
  map_smul' c u := funext fun n => smul_comm _ c (u n)

theorem atHeight_id (u : Family e μ) : atHeight 0 u = u := by
  funext n
  simp [atHeight]

theorem atHeight_comp (h k : ℝ) (u : Family e μ) :
    atHeight h (atHeight k u) = atHeight (h+k) u := by
  funext n
  simp only [atHeight,smul_smul,Real.rpow_add (by positivity : 0 < (2^n:ℝ)),mul_inv]

theorem atHeight_add (h : ℝ) (u v : Family e μ) :
    atHeight h (u + v) = atHeight h u + atHeight h v :=
  map_add (heightMap e μ h) u v

theorem atHeight_sub (h : ℝ) (u v : Family e μ) :
    atHeight h (u - v) = atHeight h u - atHeight h v :=
  map_sub (heightMap e μ h) u v

theorem atHeight_neg (h : ℝ) (u : Family e μ) :
    atHeight h (-u) = -atHeight h u :=
  map_neg (heightMap e μ h) u

theorem atHeight_smul (h c : ℝ) (u : Family e μ) :
    atHeight h (c • u) = c • atHeight h u :=
  map_smul (heightMap e μ h) c u

theorem atHeight_sum (h : ℝ) (s : Finset α) (u : α → Family e μ) :
    atHeight h (∑ j ∈ s, u j) = ∑ j ∈ s, atHeight h (u j) :=
  _root_.map_sum (heightMap e μ h) u s

theorem atHeight_act (h : ℝ) (T : End ℝ (Kernel e)) (u : Family e μ) :
    atHeight h (act μ T u) = act μ T (atHeight h u) := rfl

theorem atHeight_D [IsTopologicalGroup G] (law : smoothLaw e)
    (h : ℝ) (x : L) (u : Family e μ) :
    atHeight h (D law x u) = D law x (atHeight h u) := rfl

theorem atHeight_pow [IsTopologicalGroup G] (law : smoothLaw e)
    (h : ℝ) (x : L) (k : ℕ) (u : Family e μ) :
    atHeight h ((D law x ^ k) u) = (D law x ^ k) (atHeight h u) := by
  rw [D_test,← act_pow,atHeight_act]

end QINilpotent.PaperI.Estimates
