module

public import QINilpotent.PaperI.EstimateTests.Cancellation

/-! The one-sided kernel decompositions for the return theorem in Paper I
§4. The algebraic word decomposition of Paper II §2 also suffices here,
as the kernels to be decomposed are fixed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

open FiniteType

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {φ : Kernel e} {n m : ℕ} {ι : Type*}

theorem transpose_last (law : smoothLaw e) (Z : ι → L) (w : List ι)
    (j : ι) (φ : Kernel e) :
    transposeWord law Z (w++[j]) φ = -testField law univ (Z j) (transposeWord law Z w φ) := by
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append,transposeWord,ih]

theorem WordCancel.of_word (law : smoothLaw e) (i : V →ₗ[ℝ] L) (v : ι → V)
    (w : List ι) (φ : Kernel e) :
    WordCancel law i w.length (transposeWord law (fun j => i (v j)) w φ) := by
  intro F hF
  rw [← word_on_test]
  have zero := hF.reindex v w rfl
  exact LinearMap.congr_fun zero _

variable [Fintype ι] (v : Basis ι ℝ V)

theorem split_word (law : smoothLaw e)
    (h : φ ∈ wordRange law (fun j => i (v j)) univ (n+1)) :
    ∃ f : ι → Kernel e, (∀ j, WordCancel law i n (f j)) ∧
      ∑ j, testField law univ (i (v j)) (f j) = φ := by
  classical
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,ψ,rfl⟩ := hx
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton w j _ =>
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.add_right_cancel_iff] at hw
      subst n
      let g := transposeWord law (fun a => i (v a)) w ψ
      refine ⟨fun a => if j = a then -g else 0,fun a => ?_,?_⟩
      · dsimp only
        split
        · exact (WordCancel.of_word law i v w ψ).neg
        · exact fun _ _ => map_zero _
      · simp only [apply_ite,map_zero,map_neg,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
        exact (transpose_last law (fun a => i (v a)) w j ψ).symm
  | zero =>
    exact ⟨fun _ => 0,fun _ _ _ => map_zero _,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨f,hf,rfl⟩ := a
    obtain ⟨g,hg,rfl⟩ := b
    refine ⟨fun j => f j + g j,fun j F hF => ?_,?_⟩
    · rw [map_add,hf j F hF,hg j F hF,zero_add]
    · simp only [map_add,Finset.sum_add_distrib]
  | smul t x _ a =>
    obtain ⟨f,hf,rfl⟩ := a
    refine ⟨fun j => t • f j,fun j F hF => ?_,?_⟩
    · rw [map_smul,hf j F hF,smul_zero]
    · simp only [map_smul,Finset.smul_sum]

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν] (H : Stratified e δ i c)

theorem Cancels.left (h : Cancels ν (c*(m-1)+1+1) φ) :
    ∃ f : ι → Kernel e, (∀ j, Cancels ν m (f j)) ∧
      ∑ j, testField (stratifiedLaw H) univ (i (v j)) (f j) = φ := by
  obtain ⟨f,hf,eq⟩ := split_word v _ (decompose H ν v isOpen_univ (connected_chart e) φ h)
  exact ⟨f,fun j => (hf j).ordinary H le_rfl,eq⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem poly_one {p : L → ℂ} (h : Poly 1 p) : ∀ x, p x = p 0 := by
  generalize he : 1 = k at h
  induction h with
  | zero | const => exact fun _ => rfl
  | add _ _ h g => exact fun x => congrArg₂ (· + ·) (h he x) (g he x)
  | @mul m l p h _ =>
    have : m = 0 := by omega
    subst m
    simp [h.at_zero]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem cancel_one_iff : Cancels ν 1 φ ↔ mass ν φ = 0 := by
  refine ⟨Cancels.mass_eq,fun h p hp => ?_⟩
  rw [funext (poly_one hp),integral_smul_const]
  exact (congrArg (fun r : ℝ => r • p 0) h).trans (zero_smul _ _)

end QINilpotent.PaperI.Estimates
