module

public import QINilpotent.PaperI.EstimateDrift.Pull

/-! Conjugating the two Schwartz functions in the time octave. The
weight equation is only needed for the pairs occurring in the drift. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling Geometry.Free
namespace Drift
variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c) (z : κ → ℝ)
    (A : GradedScale F.e) (T : Letters ι)
    (eig : ∀ j r, A.act r (F.i (R.b j)) = r^T.weight j • F.i (R.b j))
    (wt : ∀ k, T.weight R.y = T.weight (R.i k) + T.weight (R.j k))

include eig wt

theorem commute (r : ℝ) (x : F.L) :
    A.act r (R.linear F z x) = R.linear F z (A.act r x) :=
  R.linear_commute F z _ (A.bracket F.H.smooth r) (fun j => r^T.weight j)
    (fun j => eig j r) (fun k => by rw [wt,pow_add]) x

theorem twisted_weight (j : ι) (r : ℝ) :
    A.act r (twisted R F z j) = r^T.weight j • twisted R F z j := by
  rw [twisted,commute R F (-z) A T eig wt,eig,map_smul]

theorem pull_push {r : ℝ} (hr : 0 < r) (f : 𝓢(F.L, ℝ)) :
    pull R F z (A.push hr f) = A.push hr (pull R F z f) := by
  ext x
  rw [pull_apply,A.push_apply,A.push_apply,pull_apply,commute R F z A T eig wt]

variable [MeasurableSpace F.L] [BorelSpace F.L] {ν : Measure F.L} [IsAddHaarMeasure ν]
    {q : ℝ} {hq : 1 < q} {P : Operator ι}

noncomputable def octave
    (O : Octave A ν (onS F.H.central (F.i ∘ R.b) P) hq) :
    Octave A ν (onS F.H.central (twisted R F z) P) hq where
  kernel := pull R F z O.kernel
  primitive := pull R F z O.primitive
  mass := (R.integral F z ν O.kernel).trans O.mass
  identity := by
    rw [pull_op,O.identity,map_sub,pull_push R F z A T eig wt]

end Drift
end Heat

end QINilpotent.PaperI.Estimates
