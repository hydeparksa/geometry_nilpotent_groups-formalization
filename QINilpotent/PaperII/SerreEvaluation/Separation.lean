module

public import QINilpotent.PaperII.SerreEvaluation.Descent

/-! On one ordinary layer the original coroots distinguish the multidegrees. Hence the kernel splits over those multidegrees. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {o : ι} {u v : Positive K A} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : Chevalley K A L}
namespace Evaluation
variable (f : Evaluation s)
variable [Fintype ι]

theorem degree_eq (p : PositiveDatum (A.base o)) (a : d o = e o)
    (b : ∀ i : Node o, mark A i.val d = mark A i.val e) : d = e := by
  let c : Node o → ℤ := fun i => d i.val - e i.val
  have t : insertZero c = d - e := by
    ext i
    by_cases h : i = o
    · simp [h,a]
    exact insert_node c ⟨i,h⟩
  have z : c = 0 := by
    apply p
    intro i
    rw [← mark_base,t,sub_eq_add_neg,mark_add,mark_neg,b i,add_neg_cancel,mul_zero]
  apply sub_eq_zero.mp
  rw [← t,z]
  ext i
  simp [insertZero]

theorem independent [CharZero K] (p : PositiveDatum (A.base o)) (n : ℤ) :
    iSupIndep (fun d : {d : ι → ℤ // d o = n} => (slice K A d.val).map f.map.toLinearMap) := by
  let T (i : Node o) := ad K L (s.H i.val)
  have g : ∀ i j, Commute (T i) (T j) := by
    intro i j
    apply LinearMap.ext
    intro x
    change ⁅s.H i.val,⁅s.H j.val,x⁆⁆ = ⁅s.H j.val,⁅s.H i.val,x⁆⁆
    rw [leibniz_lie,s.hh,zero_lie,zero_add]
  have z := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T (fun i j =>
    End.mapsTo_maxGenEigenspace_of_comm (g j i))
  have a : Function.Injective (fun d : {d : ι → ℤ // d o = n} =>
      fun i : Node o => (mark A i.val d.val : K)) := by
    intro d e h
    exact Subtype.ext (degree_eq p (d.property.trans e.property.symm)
      (fun i => Int.cast_injective (α := K) (congrFun h i)))
  refine (z.comp a).mono (fun d => le_iInf fun i =>
    le_trans ?_ End.eigenspace_le_maxGenEigenspace)
  rintro _ ⟨x,h,rfl⟩
  exact End.mem_eigenspace_iff.mpr (f.weight _ h)

theorem kernel_induction [CharZero K] (p : PositiveDatum (A.base o)) {n : ℤ}
    (m : u ∈ layer K A o n) (k : f.map u = 0) (N : Submodule K (Positive K A))
    (h : ∀ d, d o = n → ∀ x ∈ slice K A d, f.map x = 0 → x ∈ N) : u ∈ N := by
  let S := fun d : {d : ι → ℤ // d o = n} => slice K A d.val
  obtain ⟨v,a,e⟩ := (Submodule.mem_iSup_iff_exists_finsupp S u).mp m
  change ∑ d ∈ v.support, v d = u at e
  rw [← e,map_sum] at k
  have t := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (f.independent p n)
    v.support (fun d => f.map (v d)) (fun d _ => ⟨v d,a d,rfl⟩) k
  rw [← e]
  exact N.sum_mem (fun d hd => h _ d.property _ (a d) (t d hd))

end Evaluation

end QINilpotent.PaperII.Serre
