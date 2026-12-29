module

public import QINilpotent.PaperII.Shared.Normal
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Coset part of red:normal. The input is preservation along generator
lines. All closures and the quotient distance here use the ambient metric. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric NNReal
variable {G : Type*} [Group G]

def respects (F : G → G) (H : Subgroup G) : Prop :=
  ∀ x y, x⁻¹ * y ∈ H → (F x)⁻¹ * F y ∈ H

def along (F : G → G) (S : Set G) (H : Subgroup G) : Prop :=
  ∀ g ∈ S, ∀ x, (F x)⁻¹ * F (x*g) ∈ H

theorem coset_image {F : G ≃ G} {H : Subgroup G}
    (h : respects F H) (hi : respects F.symm H) (x : G) :
    F '' {y | x⁻¹ * y ∈ H} = {y | (F x)⁻¹ * y ∈ H} := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact h x z hz
  · intro hy
    refine ⟨F.symm y, ?_, F.apply_symm_apply _⟩
    simpa using hi (F x) y hy

variable [MetricSpace G] [IsTopologicalGroup G]

def leaf (S : Set G) := (Subgroup.closure S).topologicalClosure

def normalLeaf (S : Set G) := (Subgroup.normalClosure S).topologicalClosure

theorem leaf_le_normalLeaf (S : Set G) : leaf S ≤ normalLeaf S := by
  apply Subgroup.topologicalClosure_minimal
  · exact (Subgroup.closure_le _).mpr (fun _ hg =>
      (Subgroup.normalClosure S).le_topologicalClosure (Subgroup.subset_normalClosure hg))
  · exact (Subgroup.normalClosure S).isClosed_topologicalClosure

theorem respects_leaf {F : G → G} {S : Set G} (hc : Continuous F)
    (h : along F S (leaf S)) : respects F (leaf S) := by
  let H := leaf S
  let A : Subgroup G := {
    carrier := {g | ∀ x, (F x)⁻¹ * F (x*g) ∈ H}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb x
      simpa only [mul_assoc, mul_inv_cancel_left] using H.mul_mem (ha x) (hb (x*a))
    inv_mem' := by
      intro a ha x
      simpa using H.inv_mem (ha (x*a⁻¹)) }
  have closed : IsClosed (A : Set G) := by
    change IsClosed {g | ∀ x, (F x)⁻¹ * F (x*g) ∈ H}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => (Subgroup.closure S).isClosed_topologicalClosure.preimage
      (show Continuous (fun g => (F x)⁻¹ * F (x*g)) from
        continuous_const.mul (hc.comp (continuous_const.mul continuous_id)))
  have inc : H ≤ A :=
    (Subgroup.closure S).topologicalClosure_minimal ((Subgroup.closure_le A).mpr h) closed
  intro x y hy
  have hxy : ∀ z, (F z)⁻¹ * F (z*(x⁻¹*y)) ∈ H := inc hy
  simpa using hxy x

theorem periods_closed {X : Type*} [MetricSpace X] {f : G → X} (hf : Continuous f) :
    IsClosed (periods f : Set G) := by
  change IsClosed {g | ∀ x, f (x*g) = f x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq
    (hf.comp (continuous_const.mul continuous_id)) continuous_const

variable [IsIsometricSMul G G]

omit [IsTopologicalGroup G] in
theorem infDist_left {H : Subgroup G} {a : G} (ha : a ∈ H) (x : G) :
    infDist (a*x) (H : Set G) = infDist x (H : Set G) := by
  have image : (fun y => a*y) '' (H : Set G) = H := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact H.mul_mem ha hy
    · intro hz
      exact ⟨a⁻¹*z, H.mul_mem (H.inv_mem ha) hz, mul_inv_cancel_left a z⟩
  have h := infDist_image (x := x) (t := (H : Set G)) (isometry_mul_left a)
  rwa [image] at h

omit [IsTopologicalGroup G] in
theorem infDist_on_coset {H : Subgroup G} [H.Normal] {x y : G} (h : x⁻¹*y ∈ H) :
    infDist y (H : Set G) = infDist x (H : Set G) := by
  simpa [mul_assoc] using infDist_left (Subgroup.Normal.conj_mem _ h x) x

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (T : Triangular e) {K : ℝ≥0}

include T in
theorem respects_normalLeaf {F : G → G} {S : Set G} (hf : LipschitzWith K F)
    (h : along F S (leaf S)) : respects F (normalLeaf S) := by
  let H := normalLeaf S
  have : H.Normal := (Subgroup.normalClosure S).is_normal_topologicalClosure
  intro x y hy
  let d (z : G) := infDist ((F x)⁻¹ * F z) (H : Set G)
  have hd : LipschitzWith K d := by
    simpa only [one_mul, Function.comp_def, d] using
      (lipschitz_infDist_pt (H : Set G)).comp ((isometry_mul_left (F x)⁻¹).lipschitzWith.comp hf)
  have gen : S ⊆ (periods d : Set G) := by
    intro g hg z
    apply infDist_on_coset (H := H)
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      (show (F z)⁻¹ * F (z*g) ∈ H from leaf_le_normalLeaf S (h g hg z))
  have norm := periods_normal T hd
  have inc : H ≤ periods d := (Subgroup.normalClosure S).topologicalClosure_minimal
    (Subgroup.normalClosure_le_normal gen) (periods_closed hd.continuous)
  have eq : d (x * (x⁻¹*y)) = d x := inc hy x
  have zero : d x = 0 := infDist_zero_of_mem (by simp : (F x)⁻¹ * F x ∈ H)
  rw [mul_inv_cancel_left, zero] at eq
  exact ((Subgroup.normalClosure S).isClosed_topologicalClosure.mem_iff_infDist_zero
    ⟨1,H.one_mem⟩).mpr eq

omit [IsTopologicalGroup G] in
/-- The quotient map inherits the same Lipschitz bound. For normal H the
two infima are precisely the distances between the respective cosets. -/
theorem quotient_bound {F : G → G} {H : Subgroup G} (hf : LipschitzWith K F)
    (hr : respects F H) (x y : G) :
    infDist ((F x)⁻¹ * F y) (H : Set G) ≤ (K : ℝ) * infDist (x⁻¹ * y) (H : Set G) := by
  have bound (z : G) (hz : z ∈ H) :
      infDist ((F x)⁻¹ * F y) (H : Set G) ≤ (K : ℝ) * dist (x⁻¹ * y) z := by
    have h := hr x (x*z) (by simpa using hz)
    apply (infDist_le_dist_of_mem h).trans
    rw [dist_mul_left, ← dist_mul_left x (x⁻¹*y) z, mul_inv_cancel_left]
    exact hf.dist_le_mul _ _
  rcases K.coe_nonneg.eq_or_lt with hK | hK
  · simpa [← hK] using bound 1 H.one_mem
  rw [mul_comm, ← div_le_iff₀ hK]
  exact (le_infDist ⟨1,H.one_mem⟩).mpr fun z hz =>
    (div_le_iff₀ hK).mpr (by rw [mul_comm]; exact bound z hz)

end QINilpotent.PaperII
