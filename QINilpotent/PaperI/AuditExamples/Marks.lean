module

public import QINilpotent.PaperI.AuditExamples.Frames

/-! Cut primitives, measurements and the least ideal for the contact samples computed in the original regular hull. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable local instance : MetricSpace H := Paths.metric e smooth
local instance : IsIsometricSMul H H := Paths.left e smooth

namespace Family

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {T : System μ} (P : Family T) (hj : Measurable (Function.uncurry T.shift))

theorem hull_data : (P.hull hj).data (subdivision e smooth) = P.F := rfl

theorem hull_rep (a : V) :
    (fun ω => (P.hull hj).jet ω a) =ᵐ[μ] rep (P.θ a) :=
  (P.realises a).unique (rep_real _)

theorem hull_first (h : P.Identity) : (P.hull hj).firstMark O.p = O.p :=
  funext fun a => ((P.hull hj).firstMark_eq (P.hull_rep hj) O.p a).trans (h a)

theorem hull_second (z : ℕ → Values Plane (Hilbert μ)) (j : ℕ) (a : V) :
    (P.hull hj).secondSeq O.p O.q O.γ z j a = (initial e T.S e P.θ).qseq O z j a := by
  rw [(P.hull hj).secondSeq_eq (P.hull_rep hj) O, P.hull_action]

theorem hull_cuts {M : ℕ → Space T.S} (h : Common e M) :
    ScalarCuts e (P.hull hj).shift.koopman (fun j => (M j).P) := by
  rw [P.hull_action]
  exact h.scalarCuts T.stationary

theorem hull_primitive {M : ℕ → Space T.S}
    {z : ℕ → Values Plane (Hilbert μ)} (k : ∀ j, Plain e (M j) ((initial e T.S e P.θ).original O) (z j)) :
    (P.hull hj).Primitive (fun j => (M j).P) O.p z := by
  intro j f
  refine ⟨(M j).eq (k j f).1,fun a => ?_⟩
  have v := ((P.hull hj).discrepancy_real (P.hull_rep hj) O a) f
  rw [P.hull_action] at v ⊢
  exact ⟨_,v,(k j f).2 a⟩

theorem hull_attained (N : Submodule ℝ V) :
    (P.hull hj).WeakAttained N ↔ P.F.Attained e T.S N := by
  rw [(P.hull hj).weak_attained_iff C C (subdivision e smooth) (subdivision e smooth),
    P.hull_action,P.hull_data]

theorem hull_least (h : P.F.Least e T.S ⊤) :
    ∀ N : Submodule ℝ V, e.ideal N → ((P.hull hj).WeakAttained N ↔ N = ⊤) := by
  intro N hN
  rw [P.hull_attained]
  exact ⟨fun k => top_unique (h.le hN k),fun k => k.symm ▸ h.attained⟩

end Family

end QINilpotent.PaperI.Examples.Heis
