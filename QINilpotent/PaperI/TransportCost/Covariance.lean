module

public import QINilpotent.PaperI.TransportCost.Windows

/-! Transport by a fixed group element. Compare two approximate primitives before differentiating in the ambient group. -/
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
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}
variable {f : Module.End ℝ U} {g : G} {C : U →ₗ[ℝ] Dual ℝ U}

omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem derivative_conj {r s : Hilbert μ} (h : S.HasD e X r s)
    (conj : ∀ t : ℝ, e.exp (t • Y) * g = g * e.exp (t • X)) :
    S.HasD e Y (S.T g r) (S.T g s) := by
  unfold Action.HasD at *
  simp_rw [← S.mul,conj,S.mul g]
  exact (S.T g).hasFDerivAt.comp_hasDerivAt _ h

namespace Windows

include P

omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem transport (h : Windows e S X x cost u) (hy : Well y) (hz : Well z)
    (pres : ∀ l a, 0 ≤ a → cost l a → cost (l.comp f) a)
    (conj : ∀ t : ℝ, e.exp (t • Y) * g = g * e.exp (t • X))
    (der : ∀ l, S.HasD e Y (z l) (rot S g f x l - y l)) :
    Windows e S Y y cost (fun n => rot S g f (u n) - z) := by
  refine ⟨hy,fun n => ((h.terms n).rot P g f).sub hz,fun l a ha c => ?_⟩
  have k := h.approx _ _ ha (pres _ _ ha c)
  obtain ⟨d,r,w⟩ := k.error
  refine ⟨hy _,(k.size.shift P g).sub (.fixed (hz _) ha),
    fun n => S.T g (d n) - (rot S g f x l - y l), (r.shift P g).congr fun n => ?_,
    fun n => (derivative_conj (w n) conj).sub (der l)⟩
  rw [map_sub,rot_apply]
  rw [sub_sub_eq_add_sub,add_sub_cancel]

variable [FiniteDimensional ℝ U]

include strong law

theorem covariance (h : Windows e S X x cost u) (k : Windows e S Y y cost u)
    (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (short : B ∈ shortPairs cost) (hz : Well z)
    (pres : ∀ l a, 0 ≤ a → cost l a → cost (l.comp f) a)
    (conj : ∀ t : ℝ, e.exp (t • Y) * g = g * e.exp (t • X))
    (der : ∀ l, S.HasD e Y (z l) (rot S g f x l - y l))
    (eq : ∀ p q, B (f p) (f q) = C p q) (sk : ∀ p q, B p q = -B q p)
    {r s : Hilbert μ} (a : Tendsto (fun n => Q S J (bi C (u n) x)) atTop (𝓝 r))
    (b : Tendsto (fun n => Q S J (bi B (u n) y)) atTop (𝓝 s)) :
    S.T g r = s + Q S J (bi B z y) + Q S J (bi B z (rot S g f x)) := by
  have j := h.transport P k.good hz pres conj der
  obtain ⟨w,_,lim⟩ := k.limit P strong law mem short
  obtain rfl : w = s := tendsto_nhds_unique (lim _ k) b
  have hx := h.good.rot P g f
  have d := j.correction P strong law mem short hz (hx.sub k.good) der
  rw [bi_skew k.good hz sk,map_neg,neg_neg] at d
  apply tendsto_nhds_unique (((S.T g).continuous.tendsto _).comp a)
  refine (((lim _ j).add d).add_const (Q S J (bi B z (rot S g f x)))).congr'
    (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  have hu := (h.terms n).rot P g f
  rw [bi_right_sub (hu.sub hz) hx k.good,map_sub,bi_left_sub hu hz hx,map_sub,
    bi_rot (h.terms n) h.good P g f eq,q_comm]
  abel

end Windows

end QINilpotent.PaperI.Transport
