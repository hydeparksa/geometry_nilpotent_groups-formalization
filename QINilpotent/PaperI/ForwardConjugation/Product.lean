module

public import QINilpotent.PaperI.RowCosts.Bound

/-! The two end pieces of a conjugated word have equal cost. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} (T : Spatial S) (strong : S.Strong)
    {α : L →ₗ[ℝ] V →ₗ[ℝ] Hilbert μ} (mom : ∀ a v, PolyMoments μ (α a v))
    {p : ℝ≥0∞}
variable (coc : ∀ g k v, R.c α S (g*k) v =
    R.c α S g v + S.T g (R.c α S k (R.T g⁻¹ v))) {D : Subgroup G}
    (triv : ∀ g ∈ D, ∀ v, R.T g v = v)

include coc

omit [FiniteDimensional ℝ V] [IsProbabilityMeasure μ] in
theorem forward_inverse (x : G) (v : V) :
    S.T x (R.c α S x⁻¹ (R.T x⁻¹ v)) = -R.c α S x v := by
  have hh := coc x x⁻¹ v
  rw [mul_inv_cancel,R.zero] at hh
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh.symm)

include T triv

omit [FiniteDimensional ℝ V] [IsProbabilityMeasure μ] in
theorem end_size (x : G) {y : G} (hy : y ∈ D) (v : V) (p : ℝ≥0∞) :
    size p (S.T (x*y) (R.c α S x⁻¹ (R.T (x*y)⁻¹ v))) =
      size p (R.c α S x v) := by
  rw [T.size_eq,mul_inv_rev,map_mul R.T,mul_apply_eq_comp,triv _ (D.inv_mem hy),
    ← T.size_eq x,forward_inverse R coc,size_neg]

include mom strong

theorem conjugate_bound (x : G) {y : G} (hy : y ∈ D) (v : V)
    (hp : 1 ≤ p) (ht : p ≠ ∞) :
    |size p (R.c α S (x*y*x⁻¹) v) - size p (R.c α S y (R.T x⁻¹ v))| ≤
      2 * size p (R.c α S x v) := by
  have all := forward_all R T strong mom
  rw [← T.size_eq x (R.c α S y _)]
  refine (size_diff (all _ _) (T.all _ (all _ _)) hp ht).trans ?_
  rw [coc,coc,add_right_comm,add_sub_cancel_right]
  refine (size_add (all _ _) hp ht _).trans ?_
  rw [end_size R T coc triv x hy,two_mul]

theorem forward_length (v : V) : Length D (fun g p => size p (R.c α S g v)) where
  one p _ _ := by rw [R.zero,zero p]
  inv g hg p _ _ := by
    have hh := forward_inverse R coc g v
    rw [triv _ (D.inv_mem hg)] at hh
    rw [← T.size_eq g (R.c α S g⁻¹ _),hh,size_neg]
  mul g hg k _ p hp ht := by
    rw [coc,triv _ (D.inv_mem hg)]
    refine (size_add (forward_all R T strong mom _ _) (le_trans (by norm_num) hp) ht _).trans ?_
    rw [T.size_eq]

end QINilpotent.PaperI.Scaling
