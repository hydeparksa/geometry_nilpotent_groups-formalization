module

public import QINilpotent.PaperI.ExteriorLong.Interface
public import QINilpotent.PaperI.LoopKappa.Theorem

/-! Ray bounds on the second physical readings pass from a basis to every first-slot vector. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {n : ℕ} (hc : OnCompacts μ B.b)


variable {κ : Type*} [Fintype κ]

include hc Q in
omit [FiniteDimensional ℝ U] in
theorem kappa_linear :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (p : Dual ℝ M)
      (J : SecondMark e I (avg θ)) (f : Basis κ ℝ U) (Z : L) (q : ℝ),
    (∀ i, RayPower e (Loops.price e B J.ref V.p V.s (secondRow V p (f i))) Z q) →
    ∀ x : U, RayPower e (Loops.price e B J.ref V.p V.s (secondRow V p x)) Z q := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p J f Z q ray x
  let k := fun y => Loops.raw e B J.ref V.p V.s (secondRow V p y)
  let a := fun i => f.repr x i
  choose L₀ hL pay using ray
  have K : Allowance (fun p => ∑ i, |a i| * L₀ i p) :=
    Allowance.sum (fun i _ => (hL i).scale (abs_nonneg _))
  refine ⟨_,K,fun R hR t ht r hr he => ?_⟩
  let g := e.exp (t • Z)
  have mem (i : κ) : HasMoments μ (k (f i) g) :=
    (compact_raw e B J.ref V.p V.s (secondRow V p (f i)) hc Q).all LinearMap.id g
  have all (i : κ) (_ : i ∈ Finset.univ) : MemLp (a i • k (f i) g) r μ :=
    (mem i r he).const_smul (a i)
  have eq : k x g = ∑ i, a i • k (f i) g := by
    funext w
    let l := psi V p (Powers.comparison d (V.s.comp V.p) (J.ref (e.exp.symm g)) (B.b g w))
    change l x = _
    rw [Finset.sum_apply]
    have h := congrArg l (f.sum_repr x)
    rw [_root_.map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  change lpNorm (k x g) r μ ≤ _
  rw [eq,Finset.sum_mul]
  refine (lpNorm_sum_le all (le_trans (by norm_num) hr)).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pay i R hR t ht r hr he) (abs_nonneg _)

end Exterior

end QINilpotent.PaperI
