module

public import QINilpotent.PaperI.TwistedSecond.Data

/-! The mean of the second logarithm and the single mixed pairing determine one constant for every direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
    (g : MC e S χ) (hi : Attains N χ)
    {u : Values U (Hilbert μ)} {z : H}

namespace Relative
variable (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → F t = a)
variable (r : Link e S ψ χ V T u z)
include correct r

include hi g in
theorem offset {B : L →ₗ[ℝ] H} (b : h.Matches hS law hn V T hP F B) :
    ∃ w ∈ second N, ∀ B' : L →ₗ[ℝ] H,
      (∀ a, B' a - B a ∈ second N) →
      (∀ a, T.p (B' a - B a) = T.p ⁅avg ψ a,w⁆) →
      g.Matches hS law hi V T hP F B' := by
  let c := vectorLimit F (fun j => pair (beta V T) (h.prim hS law hn V hP j) u)
  let w := T.s (T.p z + (1/2:ℝ) • c)
  refine ⟨w,T.mem _,fun B' mem eq a => ⟨?_,fun l => ?_⟩⟩
  · have hm := (second N).sub_mem ((second N).add_mem (mem a) (b a).1) (r.diff a)
    simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using! hm
  let t := T.act (avg ψ) a
  let p := pair (beta V T) u (eta V.p ψ a + eta V.p χ a)
  have he : F (fun j => l (g.correction hS law hi V T hP j a)) -
      F (fun j => l (h.correction hS law hn V T hP j a)) = l ((1/2:ℝ) • (t c + p)) :=
    evaluated (h.solves hS law hn V hP) (g.solves hS law hi V hP) (r.act V T) r.row
      (beta V T) (beta_skew V T) (T.act (avg ψ)) (beta_action (avg ψ) V T)
      law hP r.centred F correct a l
  have off : T.p (B' a - B a) = T.p ⁅avg ψ a,z⁆ + (1/2:ℝ) • t c := by
    rw [eq]
    change t (T.p z + (1/2:ℝ) • c) = _
    rw [map_add,map_smul,show t (T.p z) = _ from T.act_proj (avg ψ) a z r.mean_mem]
  rw [← (b a).2 l] at he
  rw [show B' a - avg χ a = (B a - avg ψ a) + (B' a - B a) - (avg χ a - avg ψ a) by abel,
    map_sub,map_add,off,r.value,sub_eq_iff_eq_add.mp he,← map_add]
  apply congrArg l
  dsimp only [p]
  module

end Relative

end QINilpotent.PaperI.Mark
