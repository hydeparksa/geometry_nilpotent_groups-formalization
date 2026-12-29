module

public import QINilpotent.PaperI.ForwardConjugation.Product

/-! Reading the leading term of a transported row after an isometry. -/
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

include R T mom strong

theorem row_estimate {b k : ℕ} (hb : b < k) {X : L} (stop : (-s.s X)^k = 0)
    (y : G) (v : V) {t : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) (he : p ≠ ∞) :
    |size p (R.c α S y (R.T (e.exp (t • X))⁻¹ v)) -
      t^b * size p (R.c α S y (rowTerm s X v b))| ≤
      ∑ j ∈ (Finset.range k).erase b, t^j * size p (R.c α S y (rowTerm s X v j)) := by
  let F := R.forward strong α y
  let z (j : ℕ) := t^j • F (rowTerm s X v j)
  have hz (j : ℕ) : All (z j) := All.smul (forward_all R T strong mom _ _) _
  have hn (j : ℕ) : t^j * size p (R.c α S y (rowTerm s X v j)) = size p (z j) := by
    rw [show z j = t^j • F (rowTerm s X v j) from rfl,size_smul,
      abs_of_nonneg (by positivity : 0 ≤ t^j)]
    rfl
  have eq : R.c α S y (R.T (e.exp (t • X))⁻¹ v) = ∑ j ∈ Finset.range k, z j := by
    change F _ = _
    rw [row_series R stop,map_sum]
    simp only [map_smul,z]
  simp_rw [hn,eq]
  refine (size_diff (All.sum (fun i _ => hz i)) (hz b) hp he).trans ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hb),add_sub_cancel_right]
  exact size_sum hp he (fun i _ => hz i)

include coc triv in
theorem transported_estimate {b k : ℕ} (hb : b < k) {X : L} (stop : (-s.s X)^k = 0)
    {y : G} (hy : y ∈ D) (v : V) {t : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) (he : p ≠ ∞) :
    |size p (R.c α S (e.exp (t • X)*y*(e.exp (t • X))⁻¹) v) -
      t^b * size p (R.c α S y (rowTerm s X v b))| ≤
      2 * size p (R.c α S (e.exp (t • X)) v) +
      ∑ j ∈ (Finset.range k).erase b, t^j * size p (R.c α S y (rowTerm s X v j)) :=
  (abs_sub_le _ _ _).trans (add_le_add
    (conjugate_bound R T strong mom coc triv _ hy v hp he)
    (row_estimate R T strong mom hb stop y v ht hp he))

end QINilpotent.PaperI.Scaling
