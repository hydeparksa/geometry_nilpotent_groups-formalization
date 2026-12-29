module

public import QINilpotent.PaperI.ExteriorWeak.Curl

/-! Pulling back a stationary weak curl. In the dual expression the
derivative falls on the translated graph test. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable (strong : S.Strong) (law : smoothLaw e)
    {x y z : Hilbert μ}

omit [FiniteDimensional ℝ L] in
theorem ScalarLine.dual {V F H : G → Hilbert μ} (x : Hilbert μ)
    (formula : ∀ g, ⟪V g,embed u⟫ = ⟪x,F g⁻¹⟫)
    (cont : Continuous H)
    (line : ∀ g, HasDerivAt (fun t : ℝ => F (e.exp (t • X) * g)) (H g) 0) :
    ScalarLine e X V u (fun g => -⟪x,H g⁻¹⟫) := by
  refine ⟨(continuous_const.inner (cont.comp continuous_inv)).neg,fun g => ?_⟩
  have hh : HasDerivAt (fun t : ℝ => F (e.exp (t • X) * g⁻¹)) (H g⁻¹) (-(0:ℝ)) := by
    rw [neg_zero]
    exact line _
  have h₀ := (hasDerivAt_const (0:ℝ) x).inner ℝ
    (hh.scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg)
  simpa only [formula,Function.comp_def,mul_inv_rev,neg_smul,e.neg,one_smul,
    inner_neg_right,inner_zero_left,add_zero] using h₀

noncomputable def orbit (S : Action G (Hilbert μ)) (x : Hilbert μ) (g : G) :=
  S.T g x

def StationaryCurl (S : Action G (Hilbert μ)) (e : ExpChart G L)
    (X Y : L) (x y z : Hilbert μ) : Prop :=
  ∀ u, S.Smooth e u → ⟪x,S.D e Y u⟫ - ⟪y,S.D e X u⟫ = ⟪z,u⟫

include strong law in
theorem StationaryCurl.orbit (h : StationaryCurl S e X Y x y z) :
    Curl e R X Y (Exterior.orbit S y) (Exterior.orbit S x) (Exterior.orbit S z) := by
  refine ⟨strong _,strong _,strong _,fun u d hd => ?_⟩
  let k := embed.toLinearMap.comp d
  have graph : S.Graph e (embed u) k := fun a => (hd a).lift
  have scalar (v : Hilbert μ) (a : L) :
      ScalarLine e a (Exterior.orbit S v) u (fun g => -⟪v,S.moved e k a g⁻¹⟫) := by
    refine ScalarLine.dual (F := fun g => S.T g (embed u))
      v (fun g => by rw [S.adj,inv_inv]; rfl) (strong.moved_cont a) ?_
    intro g
    simp_rw [S.mul]
    exact graph.shift a g
  refine ⟨_,_,scalar y X,scalar x Y,fun g => ?_⟩
  rw [neg_sub_neg,show ⟪Exterior.orbit S z g,embed u⟫ = ⟪z,S.T g⁻¹ (embed u)⟫ by
    rw [S.adj,inv_inv]; rfl]
  let w := ((S.T g⁻¹).toLinearMap.comp k).comp (e.Ad (g⁻¹)⁻¹).toLinearMap
  have gr : S.Graph e (S.T g⁻¹ (embed u)) w := fun a => graph.shift a g⁻¹
  exact gr.two strong law _ _ _ _ _ h

end Exterior

end QINilpotent.PaperI
