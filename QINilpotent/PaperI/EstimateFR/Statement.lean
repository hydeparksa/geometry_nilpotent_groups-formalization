module

public import QINilpotent.PaperI.EstimateFR.Kernel
public import QINilpotent.PaperI.EstimateRockland.Invariant
public import QINilpotent.PaperI.EstimateRockland.Grading

/-! The one external statement used in heat inversion. The group
hypotheses and operator hypotheses are displayed separately. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c) (X : ι → L)
    (A : GradedScale e)

/-- A positive integral grading on the Lie algebra of a smooth group
in a single exponential chart. Contractibility records both topological
requirements. The measure on the group uses its Borel structure. -/
structure Graded (A : GradedScale e) (ν : Measure L) : Prop where
  smooth : ContDiff ℝ ∞ e.product
  inverse : ContDiff ℝ ∞ (fun x => e.exp.symm (e.exp x)⁻¹)
  contractible : ContractibleSpace G
  haar : let _ : MeasurableSpace G := borel G
         IsHaarMeasure (ν.map e.exp)
  full : ⨆ n, A.layer n = ⊤
  direct : iSupIndep A.layer
  positive : A.layer 0 = ⊥
  finite : {n | A.layer n ≠ ⊥}.Finite
  bracket : ∀ {n m : ℕ} {x y : L}, x ∈ A.layer n → y ∈ A.layer m →
    e.ad x y ∈ A.layer (n+m)
  dilation : ∀ {n : ℕ} {x : L}, x ∈ A.layer n → ∀ r, A.act r x = r^n • x

omit [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem layer_dilation {n : ℕ} {x : L} (h : x ∈ A.layer n) (r : ℝ) :
    A.act r x = r^n • x := by
  apply A.basis.ext_elem
  intro j
  change A.basis.coord j (A.act r x) = A.basis.coord j (r^n • x)
  rw [A.coord,map_smul,smul_eq_mul]
  have k := A.coord x 2 j
  rw [A.mem_layer.mp h,map_smul,smul_eq_mul] at k
  rcases mul_eq_mul_right_iff.mp k with eq|eq
  · rw [(pow_right_strictMono₀ one_lt_two).injective eq]
  · rw [eq,mul_zero,mul_zero]

include H in
theorem graded : Graded A ν where
  smooth := H.smooth
  inverse := by
    simp_rw [← exp_neg,e.exp.symm_apply_apply]
    exact contDiff_id.neg
  contractible := e.exp.symm.contractibleSpace
  haar := by
    let : MeasurableSpace G := borel G
    let : BorelSpace G := ⟨rfl⟩
    exact haar_exp e δ H.smooth ν
  full := A.full
  direct := A.independent
  positive := A.absent (by rintro ⟨j,hj⟩; exact (A.positive j).ne' hj)
  finite := (finite_range A.weight).subset fun _ h => by
    by_contra ht
    exact h (A.absent ht)
  bracket := fun h k => A.graded H.smooth h k
  dilation := fun h => layer_dilation A h

universe u

/-- The properties of the operator in Definition 2.7 and §2.3.
Formal self-adjointness is imposed already in the free algebra.
Real coefficients are part of the type of the operator. -/
structure PositiveRockland (A : GradedScale e) (ν : Measure L) (C : CentralFiltration e c)
    (X : ι → L) (P : Operator ι) (d : ℕ) : Prop where
  degree : 0 < d
  invariant : LeftInvariant C X P
  homogeneous : HomogeneousS A d (onS C X P)
  self : adj P = P
  positive : Operator.Positive ν C.smooth X P
  injective : Rockland.{u} X C.smooth P

/-- Fischer and Ruzhansky, *Sobolev spaces on graded Lie groups*,
Ann. Inst. Fourier 67 (2017), Theorem 2.8, pp. 1682–83, in particular
(2.9), (2.11) and the smoothness and distributional equation on positive
times. Only these conclusions in the given chart and on the indicated
family of real operators are used. -/
def FischerRuzhansky (A : GradedScale e) (ν : Measure L)
    (C : CentralFiltration e c) (X : ι → L) : Prop :=
  Graded A ν → ∀ {P : Operator ι} {d : ℕ}, PositiveRockland.{u} A ν C X P d →
    Nonempty (KernelData A ν C X P d)

theorem solution (FR : FischerRuzhansky.{u} A ν H.central X)
    {P : Operator ι} {d : ℕ} (h : PositiveRockland.{u} A ν H.central X P d) :
    Nonempty (Solution A ν (onS H.central X P) d) := by
  obtain ⟨K⟩ := FR (graded ν H A) h
  exact ⟨K.solution⟩

end Heat

end QINilpotent.PaperI.Estimates
