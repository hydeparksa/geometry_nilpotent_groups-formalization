module

public import QINilpotent.PaperI.ConeContact.Linear

/-! Normal periods pass from the first displacement modulo the common kernel to both remaining coordinates. The commutator therefore vanishes whenever one letter belongs to the given subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {B : G → G}
    [IsIsometricSMul G G] [LocallyCompactSpace G] {E : Submodule ℝ V}

theorem higher_periods (b : Centred D B) (sys : System H B)
    (u : ∀ y ∈ H.horizontal.I E, ∀ x,
      offset H.horizontal B (x*y) - offset H.horizontal B x ∈ H.tensor.common) :
    H.horizontal.I E ≤ periods (third H B) := by
  have two (v : V) : H.horizontal.I E ≤ periods (fun x => middle H B x v) := by
    refine propagate H b (read_cont H v) (read_one H v) (read_scale H v) ?_
    intro a
    refine ⟨_,sys.second v a,?_⟩
    intro y m x
    have d := H.tensor.mem_common.mp (u y m x) v a
    rw [map_sub,sub_eq_zero] at d
    exact congrArg Neg.neg d
  refine propagate H b H.truncation.cz (third_one H) H.truncation.scale₃ ?_
  intro a
  exact ⟨_,sys.third a,fun y m x => congrArg Neg.neg (two a m x)⟩

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [FiniteDimensional ℝ V] in
theorem period_derivative {q : G → L} (h : H.horizontal.I E ≤ periods q)
    {v : V} (hv : v ∈ E) : horizontalD H.horizontal v q = 0 := by
  funext x
  have a : (fun r : ℝ => q (path H.horizontal x v r)) = fun _ => q x :=
    funext fun r => h (H.horizontal.mem_I E (E.smul_mem r hv)) x
  rw [horizontalD,a,deriv_const]
  rfl

theorem frozen_value (b : Centred D B) (sys : System H B)
    (u : ∀ y ∈ H.horizontal.I E, ∀ x,
      offset H.horizontal B (x*y) - offset H.horizontal B x ∈ H.tensor.common)
    {v : V} (hv : v ∈ E) (x : G) (a : V) :
    H.tensor.T (offset H.horizontal B x) v a = 0 := by
  let := H.horizontal.normal_I E
  have p := higher_periods H b sys u
  have q : H.horizontal.I E ≤ periods (horizontalD H.horizontal a (third H B)) := by
    rw [(sys.third a).value]
    exact (sys.third a).periods p
  rw [← HorizontalSystem.commutator sys,period_derivative H q hv,period_derivative H p hv]
  simp [horizontalD]

end QINilpotent.PaperI.Cones
