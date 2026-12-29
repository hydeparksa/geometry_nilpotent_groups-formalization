module

public import QINilpotent.PaperII.Spherical.Data

/-! The opposite weight line for a single simple root, allowing a double root. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s : ℝ}

namespace Context
variable (d : Context M Y μ α x)

include d

theorem bottom_line : finrank ℝ (hSpace T (mirror α μ)) = 1 :=
  (mirror_size d.toChamber d.pos μ).trans d.line

theorem last (u : UnitLowering M α X) (h : μ (coroot α) = n) :
    (X^n) x ∈ hSpace T (mirror α μ) ∧ (X^n) x ≠ 0 := by
  obtain ⟨k,r,p,_⟩ := u.length d.toChamber d.ne (mem_hSpace.mp d.top (coroot α))
    (Wall.raise_zero d.toChamber d.highest d.pos.1 u.1 d.top) d.nonzero
  have e : k = n := by exact_mod_cast r.symm.trans h
  subst k
  refine ⟨?_,p⟩
  rw [mirror,h,sub_eq_add_neg]
  simpa only [smul_neg] using WallLine.power_shift u.1 d.top n

theorem stops (l : X ∈ rootSpace M T (-α)) (m : y ∈ hSpace T (mirror α μ)) : X y = 0 := by
  by_contra z
  have a : mirror α μ + -α ∈ hWeights T := mem_weights.mpr ⟨_,root_shift l m,z⟩
  have j := d.loss a
  rw [d.single] at j
  obtain ⟨Z,u⟩ := unit_exists d.pos
  have b := (d.wall d.node u ⟨a,j⟩).1
  rw [LinearMap.add_apply,mirror_value d.ne,LinearMap.neg_apply,coroot_value d.ne] at b
  linarith

theorem mark_line (a : X ∈ rootSpace M T (-α)) (b : Z ∈ rootSpace M T (-α))
    (l : finrank ℝ (hSpace T ν) = 1) (m : y ∈ hSpace T ν) :
    br (X†) Z y = (dot α X Z * ν (coroot α)) • y := by
  have h := WallLine.neutral_line (Strings.neutral d.toChamber d.ne a b).1
    (skew_adj d.toChamber d.ne a b) l m
  rw [Strings.rotation,sub_apply,smul_apply,mem_hSpace.mp m,← mul_smul,sub_eq_zero] at h
  exact h

end Context

end QINilpotent.PaperII.Spherical
