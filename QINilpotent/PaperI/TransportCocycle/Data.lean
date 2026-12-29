module

public import QINilpotent.PaperI.TransportMotion.Along
public import QINilpotent.PaperI.ForwardConjugation.Product
public import QINilpotent.PaperI.WordPower.Intrinsic

/-! The forward increment restricted to an exponential subgroup on which the linear action vanishes. -/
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
variable [FiniteDimensional ℝ U] {r : Coeff e U} {R : Parallel e r.rows}
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {D : Submodule ℝ L}

noncomputable def scalar (e : ExpChart G L) (S : Action G (Hilbert μ))
    (F : L →ₗ[ℝ] Values U (Hilbert μ)) (l : Dual ℝ U) :=
  Scalar.integral e S (F.flip l)

noncomputable def costOf (e : ExpChart G L) (S : Action G (Hilbert μ))
    (J : Subgroup G) (F : L →ₗ[ℝ] Values U (Hilbert μ)) (l : Dual ℝ U) :=
  PowerOn J (fun g p => size p (scalar e S F l g))

structure InnerData (R : Parallel e r.rows) (S : Action G (Hilbert μ))
    (F : L →ₗ[ℝ] Values U (Hilbert μ)) (J : Subgroup G) (D : Submodule ℝ L) : Prop where
  group : e.matches J D
  good : ∀ X, Well (F X)
  vanish : ∀ Y ∈ D, r.r Y = 0
  coc : ∀ g h l, R.c F S (g*h) l =
    R.c F S g l + S.T g (R.c F S h (R.T g⁻¹ l))

namespace InnerData

variable (h : InnerData R S F J D)
include h

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [J.Normal] [FiniteDimensional ℝ U] in
theorem log {g : G} (hg : g ∈ J) : e.exp.symm g ∈ D :=
  (h.group _).mp (by rwa [e.exp.apply_symm_apply])

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [J.Normal] [FiniteDimensional ℝ U] in
theorem row {g : G} (hg : g ∈ J) (l : Dual ℝ U) : r.rows.s (e.exp.symm g) l = 0 := by
  rw [r.row,h.vanish _ (h.log hg),LinearMap.comp_zero,neg_zero]

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [J.Normal] in
theorem triv (g : G) (hg : g ∈ J) (l : Dual ℝ U) : R.T g l = l :=
  R.fixed_log _ (h.row hg l)

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [J.Normal] in
theorem restrict {g : G} (hg : g ∈ J) (l : Dual ℝ U) : R.c F S g l = scalar e S F l g :=
  R.on_row _ (h.row hg l)

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [J.Normal] [FiniteDimensional ℝ U] in
theorem mem {Y : L} (hy : Y ∈ D) (t : ℝ) : e.exp (t • Y) ∈ J :=
  (h.group _).mpr (D.smul_mem t hy)

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem ad_mem (g : G) {Y : L} (hy : Y ∈ D) : e.Ad g Y ∈ D := by
  rw [← h.group,e.exp_Ad]
  exact Subgroup.Normal.conj_mem _ ((h.group _).mpr hy) g

include P strong in
omit [FiniteDimensional ℝ L] [J.Normal] in
theorem forward (g : G) : Well (R.forward strong F g) := by
  intro l
  obtain ⟨X,rfl⟩ := e.exp.surjective g
  obtain ⟨k,hk⟩ := IsNilpotent.neg (R := Module.End ℝ (Dual ℝ U)) (x := r.rows.s X) (r.rows.nil X)
  have mom : ∀ a v, PolyMoments μ (F a v) := h.good
  obtain ⟨K,hK,b⟩ := forward_power R P strong mom hk l
  change Good (R.c F S _ _)
  refine Bound.poly ⟨forward_all R P strong mom _ _,fun p hp he => ?_⟩ hK
  simpa only [one_smul,Real.one_rpow,mul_one] using
    b 1 le_rfl 1 (by simp) p hp he

end InnerData

end QINilpotent.PaperI.Transport
