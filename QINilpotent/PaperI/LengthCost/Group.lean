module

public import QINilpotent.PaperI.PowerCost.Compare

/-! The families of strictly smaller cost form a subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G]

structure Length (D : Subgroup G) (w : G → ℝ≥0∞ → ℝ) : Prop where
  one : ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w 1 p = 0
  inv : ∀ ⦃g⦄, g ∈ D → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w g⁻¹ p = w g p
  mul : ∀ ⦃g⦄, g ∈ D → ∀ ⦃k⦄, k ∈ D → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
    w (g*k) p ≤ w g p + w k p

namespace Length
variable {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ} (l : Length D w) {h : ℝ} {x y : ℝ → G}

def shorter (l : Length D w) (h : ℝ) : Subgroup (ℝ → G) where
  carrier := {g | (∀ r : ℝ, 1 ≤ r → g r ∈ D) ∧ Below h (fun r => w (g r))}
  one_mem' := ⟨fun _ _ => D.one_mem,(Below.zero _).mono fun _ _ _ hp ht => (l.one _ hp ht).le⟩
  mul_mem' := by
    intro g k hg hk
    refine ⟨fun r hr => D.mul_mem (hg.1 r hr) (hk.1 r hr),(hg.2.add hk.2).mono ?_⟩
    exact fun r hr p hp ht => l.mul (hg.1 r hr) (hk.1 r hr) p hp ht
  inv_mem' := by
    intro g hg
    refine ⟨fun r hr => D.inv_mem (hg.1 r hr),hg.2.mono ?_⟩
    exact fun r hr p hp ht => (l.inv (hg.1 r hr) p hp ht).le

theorem difference (hx : ∀ r : ℝ, 1 ≤ r → x r ∈ D)
    (hxy : (fun r => (x r)⁻¹ * y r) ∈ l.shorter h) :
    CloseAt h (fun r => w (x r)) (fun r => w (y r)) := by
  apply hxy.2.mono
  intro r hr p hp ht
  have ha := hx r hr
  have hb : (x r)⁻¹ * y r ∈ D := hxy.1 r hr
  have hc : y r ∈ D := by simpa using D.mul_mem ha hb
  have h₁ := l.mul ha hb p hp ht
  have h₂ := l.mul hc (D.inv_mem hb) p hp ht
  rw [l.inv hb _ hp ht,mul_inv_rev,mul_inv_cancel_left,inv_inv] at h₂
  rw [mul_inv_cancel_left] at h₁
  dsimp only
  rw [abs_le]
  constructor <;> linarith

end Length

end QINilpotent.PaperI.Scaling
