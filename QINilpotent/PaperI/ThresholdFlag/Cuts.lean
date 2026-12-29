module

public import QINilpotent.PaperI.ThresholdFlag.Sum
public import QINilpotent.PaperI.ThresholdFlag.Inverse
public import QINilpotent.PaperI.ThresholdFlag.Modes

/-! Standard cuts for a prescribed flag, with their effect on monochromatic vectors. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {ι : Type*} [Fintype ι]
open Frequency

namespace Flag
variable (F : Flag e S ι)

noncomputable def band (j : ℕ) (i : ι) : Band hS e (F.M i) (F.X i) (radius j) :=
  Classical.choice (band_exists hS (F.central i) (radius j))

noncomputable def cuts (j : ℕ) := total fun i => (F.band hS j i).piece

theorem proj (j : ℕ) (x : E) :
    (F.cuts hS j).P x = ∑ i, (F.band hS j i).piece.P x :=
  total_proj _ (fun i k ne => (F.band hS j i).sub.trans
    ((F.orth i k ne).trans (Submodule.orthogonal_le (F.band hS j k).sub))) x

theorem single (j : ℕ) (i : ι) {x : E} (hx : x ∈ (F.M i).W) :
    (F.cuts hS j).P x = (F.band hS j i).piece.P x := by
  rw [F.proj,Finset.sum_eq_single i]
  · exact fun k _ ne => (F.band hS j k).piece.kill
      (Submodule.orthogonal_le (F.band hS j k).sub (F.orth i k ne.symm hx))
  simp

theorem low (j : ℕ) (i : ι) {x : E} {z : ℝ} (hx : x ∈ (F.M i).W)
    (fourier : Mode e S (F.X i) x z) (lt : |z| * radius j < 1) :
    (F.cuts hS j).P x = 0 := by
  rw [F.single hS j i hx]
  exact (F.band hS j i).low (zero_lt_one.trans_le (radius_one j)) fourier lt

theorem high (j : ℕ) (i : ι) {x : E} {z : ℝ} (hx : x ∈ (F.M i).W)
    (fourier : Mode e S (F.X i) x z) (le : 1 ≤ |z| * radius j) :
    (F.cuts hS j).P x = x := by
  rw [F.single hS j i hx]
  exact (F.band hS j i).high (zero_lt_one.trans_le (radius_one j)) hx fourier le

theorem inverse (j : ℕ) (i : ι) {x y : E} (hx : x ∈ (F.M i).W)
    (hd : S.HasD e (F.X i) x y) :
    ‖(F.cuts hS j).P x‖ ≤ factor * radius j * ‖y‖ := by
  rw [F.single hS j i hx]
  have hr := zero_lt_one.trans_le (radius_one j)
  exact ((F.band hS j i).inverse hr ((F.band hS j i).piece.mem x)
    (hd.proj _)).trans (mul_le_mul_of_nonneg_left (proj_norm _ y)
      (mul_nonneg factor_pos.le hr.le))

end Flag

end Threshold

end QINilpotent.PaperI
