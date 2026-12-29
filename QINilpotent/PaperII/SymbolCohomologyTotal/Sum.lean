module

public import QINilpotent.PaperII.SymbolCohomologyTotal.Grading

/-! Cohomology of the ideal is the finite sum of its Carnot summands. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}

namespace Total

abbrev Index (c n : ℕ) := Fin ((n+1)*(c+1)+1)

omit [FiniteDimensional ℝ V]

theorem cut_sum (H : Stratified e D i c) (B : Vec (Chain L (n+1))) :
    ∑ j : Index c n, base (cut H _ j.val) B = B := by
  have t : B ∈ ⨆ j, degree e D (n+1) j := by rw [degree_span H]; trivial
  induction t using Submodule.iSup_induction' _ with
  | zero => simp
  | add v w _ _ a b => simp only [map_add,Finset.sum_add_distrib,a,b]
  | mem j x h =>
    by_cases v : x = 0
    · simp [v]
    let r : Index c n := ⟨j,Nat.lt_succ_iff.mpr (degree_limit H h v)⟩
    rw [Finset.sum_eq_single r]
    · exact (degree_cut H).mp h
    · intro k _ hkr
      exact cut_offC H h (fun u => hkr (Fin.ext u.symm))
    exact fun h => (h (Finset.mem_univ _)).elim

theorem grades_zero {z : Cohomology H ρ n} (t : ∀ j : Index c n, grade H ρ n j.val z = 0) :
    z = 0 := by
  obtain ⟨l,rfl⟩ := (exacts H ρ n).mkQ_surjective z
  rw [zero_iff]
  intro B b
  rw [← cut_sum H B,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := t j
  rw [grade_classOf,Cohom.zero_iff] at h
  exact h _ (cut_cycles j.val b)

noncomputable def components (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    Cohomology H ρ n →ₗ[ℂ] ((j : Index c n) → Classes H ρ n j.val) :=
  LinearMap.pi fun j => grade H ρ n j.val

theorem components_injective (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    Function.Injective (components H ρ n) := by
  intro x y t
  exact sub_eq_zero.mp (grades_zero (fun j => by rw [map_sub,sub_eq_zero]; exact congrFun t j))

theorem grade_sum (z : (j : Index c n) → Classes H ρ n j.val) (j : Index c n) :
    grade H ρ n j.val (∑ k : Index c n, embed H ρ n k.val (z k)) = z j := by
  rw [map_sum,Finset.sum_eq_single j,grade_embed]
  · intro k _ h
    exact grade_off (j := j.val) (q := k.val) (fun u => h (Fin.ext u.symm)) (z k)
  exact fun h => (h (Finset.mem_univ _)).elim

theorem components_onto (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    Function.Surjective (components H ρ n) := by
  intro z
  exact ⟨∑ j : Index c n, embed H ρ n j.val (z j),funext (grade_sum z)⟩

noncomputable def decomposition (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :
    Cohomology H ρ n ≃ₗ[ℂ] ((j : Index c n) → Classes H ρ n j.val) :=
  LinearEquiv.ofBijective (components H ρ n)
    ⟨components_injective H ρ n,components_onto H ρ n⟩

end Total

end SymbolComplex.Cohom

end QINilpotent.PaperII
