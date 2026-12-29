module

public import QINilpotent.PaperI.WordLift.Independence

/-! The ordinary word tests of le:nets, in normalised coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Extension
variable {H T} (Q : Extension H T Z)
variable [IsIsometricSMul G G]

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {I : Type*} {l : Filter I} {g : I → G → V} {f : G → V}

noncomputable def pair (f : G → V) (w : List V) (v : V) : Z :=
  Q.third (H.truncation.w (travel H f w) v)

noncomputable def top (f : G → V) (w : List V) : Z :=
  Q.third (H.truncation.z (travel H f w))

structure Tests (l : Filter I) (g : I → G → V) : Prop where
  second : ∀ w w', wordPoint H w = wordPoint H w' → ∀ v,
    Tendsto (fun j => Q.pair (g j) w v - Q.pair (g j) w' v) l (𝓝 0)
  third : ∀ w w', wordPoint H w = wordPoint H w' →
    Tendsto (fun j => Q.top (g j) w - Q.top (g j) w') l (𝓝 0)
  cubic : ∀ w y, wordPoint H w = e.exp y → y ∈ stratum e i 2 → Q.third y = 0 →
    Tendsto (fun j => Q.top (g j) w) l (𝓝 0)

variable (hf : LipschitzWith K f) (hg : ∀ᶠ j in l, LipschitzWith J (g j))
    (ht : ∀ x, Tendsto (fun j => g j x) l (𝓝 (f x)))

omit [FiniteDimensional ℝ M]
include hf hg ht

theorem pair_limit (w : List V) (v : V) :
    Tendsto (fun j => Q.pair (g j) w v) l (𝓝 (Q.pair f w v)) :=
  Q.third.continuous_of_finiteDimensional.continuousAt.tendsto.comp
    ((H.truncation.cw.clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp
      (travel_tendsto H hf hg ht w))

theorem top_limit (w : List V) :
    Tendsto (fun j => Q.top (g j) w) l (𝓝 (Q.top f w)) :=
  Q.third.continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (H.truncation.cz.continuousAt.tendsto.comp (travel_tendsto H hf hg ht w))

end Extension

end QINilpotent.PaperI.Geometry
