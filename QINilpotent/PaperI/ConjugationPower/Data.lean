module

public import QINilpotent.PaperI.LengthCost.Principal

/-! The two expansions of a conjugated long segment, in the Lie algebra and in the representation. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ}
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {U : Submodule ℝ L}  {x y : L} {a b h q : ℝ}
variable {k : ℕ} {Y : ℕ → L} {v : ℕ → ℝ → ℝ≥0∞ → ℝ}

noncomputable def expansion (k : ℕ) (Y : ℕ → L) (t s : ℝ) :=
  ∑ j ∈ Finset.range k, (t^j * s) • Y j

structure Comparison (e : ExpChart G L) (D : Subgroup G) (U : Submodule ℝ L)
    (w : G → ℝ≥0∞ → ℝ) (k : ℕ) (Y : ℕ → L) (v : ℕ → ℝ → ℝ≥0∞ → ℝ) : Prop where
  length : Length D w
  matched : e.matches D U
  mem : ∀ i < k, Y i ∈ U
  raw : ∀ i < k, RayPower e w (Y i) 1
  little : ∀ i < k, Little (fun s => w (e.exp (s • Y i)))
  linear : ∀ i < k, Cost 1 (v i)
  estimate : ∃ (B : ℝ) (K : ℝ≥0∞ → ℝ), Allowance K ∧
    ∀ b < k, ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, 1 ≤ s → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
    |w (e.exp (expansion k Y t s)) p - t^b * v b s p| ≤
      K p * t^B + ∑ j ∈ (Finset.range k).erase b, t^j * v j s p

def Gains (e : ExpChart G L) (w : G → ℝ≥0∞ → ℝ)
    (Y : ℕ → L) (v : ℕ → ℝ → ℝ≥0∞ → ℝ) (j : ℕ) :=
  RayGain e w (Y j) ∧ Below 1 (v j)

def Cheaper (e : ExpChart G L) (w : G → ℝ≥0∞ → ℝ) (Y : ℕ → L)
    (v : ℕ → ℝ → ℝ≥0∞ → ℝ) (b : ℕ) (A : ℝ) (j : ℕ) :=
  (∃ u, RayPower e w (Y j) u ∧ (A+j)*u < A+b) ∧
  (∃ u, Cost u (v j) ∧ A*u+j < A+b)

theorem eventual_cheaper {u d B : ℝ} (hu : u < 1) :
    ∀ᶠ A : ℝ in atTop, A*u+d < A+B := by
  filter_upwards [eventually_gt_atTop ((d-B)/(1-u))] with A hA
  linarith [(div_lt_iff₀ (by linarith : 0 < 1-u)).mp hA]

end QINilpotent.PaperI.Scaling
