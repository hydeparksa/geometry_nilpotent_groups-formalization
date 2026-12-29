module

public import QINilpotent.PaperII.WeakMinor.Rank

/-! Rescale an embedded Euclidean plane at infinity.
Fix one ultrafilter once and for all. Compact balls give pointwise
limits and the original two Lipschitz bounds survive. -/
@[expose] public section
namespace QINilpotent.PaperII.Horizon
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {f g : E → G} {k l : ℝ≥0} {x y : G} {r : ℝ}

noncomputable def scale (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

noncomputable def filter : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance filterNeBot : (filter).NeBot := by unfold filter; infer_instance

theorem shrink : Tendsto scale filter (𝓝[>] 0) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Ultrafilter.of_le _),.of_forall pos⟩

noncomputable def blow (D : Dilations G) (f : E → G) (n : ℕ) (u : E) :=
  D.δ (scale n) ((f 0)⁻¹ * f ((scale n)⁻¹ • u))

def Limit (D : Dilations G) (f g : E → G) : Prop :=
  ∀ u, Tendsto (fun n => blow D f n u) filter (𝓝 (g u))

variable [IsIsometricSMul G G]

theorem distance (D : Dilations G) (f : E → G) (n : ℕ) (u v : E) :
    dist (blow D f n u) (blow D f n v) = scale n *
    dist (f ((scale n)⁻¹ • u)) (f ((scale n)⁻¹ • v)) := by
  rw [blow,blow,D.scale (pos n),dist_mul_left]

theorem norm_scale (n : ℕ) (u v : E) :
    scale n * dist ((scale n)⁻¹ • u) ((scale n)⁻¹ • v) = dist u v := by
  rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr (pos _).le),← mul_assoc,
    mul_inv_cancel₀ (pos _).ne',one_mul]

theorem lip (D : Dilations G) (a : LipschitzWith k f) (n : ℕ) : LipschitzWith k (blow D f n) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [distance,← norm_scale n u v,mul_left_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (a.dist_le_mul _ _) (pos n).le

theorem exists_limit [LocallyCompactSpace G] (D : Dilations G) (a : LipschitzWith k f) :
    ∃ g, Limit D f g := by
  have t (u : E) : ∃ z, Tendsto (fun n => blow D f n u) filter (𝓝 z) := by
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have m : closedBall (1 : G) (k * dist u 0) ∈ Ultrafilter.map (fun n => blow D f n u) U := by
      rw [Ultrafilter.mem_map,← Ultrafilter.mem_coe]
      apply mem_of_superset univ_mem
      intro n _
      have p : blow D f n 0 = 1 := by simp [blow]
      exact mem_closedBall.mpr (p ▸ (lip D a n).dist_le_mul u 0)
    obtain ⟨z,_,e⟩ := (compact_ball_one D _).ultrafilter_le_nhds' _ m
    exact ⟨z,by rwa [Ultrafilter.coe_map] at e⟩
  choose g h using t
  exact ⟨g,h⟩

theorem Limit.lipschitz (t : Limit D f g) (a : LipschitzWith k f) : LipschitzWith k g := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  exact le_of_tendsto ((t u).dist (t v)) (.of_forall fun n => (lip D a n).dist_le_mul u v)

theorem Limit.lower (t : Limit D f g) (a : AntilipschitzWith l f) : AntilipschitzWith l g := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  apply ge_of_tendsto (((t u).dist (t v)).const_mul (l:ℝ))
  filter_upwards with n
  rw [distance,← norm_scale n u v,mul_left_comm (l:ℝ)]
  exact mul_le_mul_of_nonneg_left (a.le_mul_dist _ _) (pos n).le

end QINilpotent.PaperII.Horizon
