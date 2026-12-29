module

public import QINilpotent.PaperI.TransportFixed.Projection
public import QINilpotent.PaperI.SmoothOrbit.Strong

/-! Weak derivatives of vectors with all moments lift to the fourth-moment graph. We can therefore integrate products by parts on every normal fixed space. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {x y dx dy : Hilbert μ} {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)

include P strong law

theorem fourth_derivative (hx : All x) (hd : All dx)
    (w : ∀ u, S.Smooth e u → ⟪dx,u⟫ = -⟪x,S.D e X u⟫) :
    (P.fourthAction strong).HasD e X (fourth x) (fourth dx) := by
  apply Window.Pairing.strong strong law
  intro u hu
  rw [embed_fourth hx,embed_fourth hd,w _ hu]

theorem strong_derivative (hx : All x) (hd : All dx)
    (w : ∀ u, S.Smooth e u → ⟪dx,u⟫ = -⟪x,S.D e X u⟫) :
    S.HasD e X x dx := by
  simpa only [embed_fourth hx,embed_fourth hd] using
    (fourth_derivative P strong law hx hd w).lift

theorem product_derivative (hx : All x) (hd : All dx) (hy : All y) (hk : All dy)
    (a : S.HasD e X x dx) (b : S.HasD e X y dy) :
    S.HasD e X (product x y) (product dx y + product x dy) :=
  (fourth_derivative P strong law hx hd (fun _ hu => a.skew (hu.hasD law X))).prod
    (fourth_derivative P strong law hy hk (fun _ hu => b.skew (hu.hasD law X)))

omit P strong law [FiniteDimensional ℝ L] [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
theorem q_kill (mem : ∀ t : ℝ, e.exp (t • X) ∈ J) (a : S.HasD e X x dx) :
    Q S J dx = 0 := by
  have b := a.proj (Space.fixed S J)
  unfold Action.HasD at b
  simp only [show ∀ t : ℝ, S.T (e.exp (t • X)) ((Space.fixed S J).P x) =
    (Space.fixed S J).P x from fun t => shift_q x (mem t)] at b
  exact b.unique (hasDerivAt_const _ _)

theorem ibp (mem : ∀ t : ℝ, e.exp (t • X) ∈ J)
    (hx : All x) (hd : All dx) (hy : All y) (hk : All dy)
    (a : S.HasD e X x dx) (b : S.HasD e X y dy) :
    Q S J (product x dy) = -Q S J (product dx y) := by
  have h := q_kill mem (product_derivative P strong law hx hd hy hk a b)
  rw [map_add,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

end QINilpotent.PaperI.Transport
