module

public import QINilpotent.PaperI.AuditMetric.Subdivision
public import QINilpotent.PaperI.ExampleRegular.Joint
public import QINilpotent.PaperI.AuditCuts.Theorem
public import QINilpotent.PaperI.AuditGauge.Theorem

/-! The concrete Heisenberg families are regular ergodic hulls for the polygon metric. Their action is the Koopman action on the same probability space. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def System.asShift (T : System μ) (hj : Measurable (Function.uncurry T.shift)) :
    Shift μ H where
  act := T.shift
  one := T.one
  mul := T.mul
  mp := T.mp
  joint := hj
  ergodic u h := T.stationary.ergodic u <| (Space.mem_fixed _ _).mpr fun g _ =>
    Lp.ext ((T.acts g u).trans (h g).symm)

theorem System.koopman (T : System μ) (hj : Measurable (Function.uncurry T.shift)) :
    (T.asShift hj).koopman = T.S := by
  have eq : (T.asShift hj).koopman.T = T.S.T := MonoidHom.ext fun g =>
    ContinuousLinearMap.ext fun u => Lp.ext <| ((T.asShift hj).apply g u).trans (T.acts g u).symm
  exact (show ∀ {A B : Action H (Hilbert μ)}, A.T = B.T → A = B by
    rintro ⟨A,hA⟩ ⟨B,hB⟩
    simp) eq

noncomputable local instance : MetricSpace H := Paths.metric e smooth
local instance : IsIsometricSMul H H := Paths.left e smooth

namespace Family

variable {T : System μ} (P : Family T) (hj : Measurable (Function.uncurry T.shift))

noncomputable def hull : RegularHull μ e e where
  shift := T.asShift hj
  map := P.u
  joint := measurable_uncurry_of_continuous_of_measurable (u := fun g ω => P.u ω g)
    (fun ω => (P.frame ω).smooth.cont) P.measurable
  based := P.based
  cocycle ω g k := P.rule g k ω
  metric := by
    refine ⟨P.K,0,fun ω => ⟨P.unit,le_rfl,fun x y => ?_,fun x y => ?_,fun z => ?_⟩⟩
    · rw [add_zero]
      exact (P.bi ω).upper x y
    · rw [sub_zero, inv_mul_le_iff₀ (zero_lt_one.trans_le P.unit)]
      exact (P.bi ω).lower x y
    · obtain ⟨x,rfl⟩ := (P.bi ω).surj z
      exact ⟨x,(dist_self _).le⟩
  jet ω := P.B ω 1
  at_zero ω a := by
    simpa only [Speed,zero_smul,e.zero,P.based,inv_one,one_mul] using (P.frame ω).line a 0
  bounded := by
    obtain ⟨b,hb,h⟩ := P.jets 0
    exact ⟨b,zero_le_one.trans hb,fun ω => (h ω).value 1⟩

theorem hull_jet : (P.hull hj).jet = fun ω => P.B ω 1 := rfl

theorem hull_map : (P.hull hj).map = P.u := rfl

theorem hull_action : (P.hull hj).shift.koopman = T.S := T.koopman hj

theorem hull_bilipschitz (ω : Ω) :
    LipschitzWith P.K.toNNReal ((P.hull hj).map ω) ∧
    AntilipschitzWith P.K.toNNReal ((P.hull hj).map ω) ∧
    Function.Surjective ((P.hull hj).map ω) :=
  ⟨((P.bi ω).metric e smooth).1,((P.bi ω).metric e smooth).2,(P.bi ω).surj⟩

end Family

end QINilpotent.PaperI.Examples.Heis
