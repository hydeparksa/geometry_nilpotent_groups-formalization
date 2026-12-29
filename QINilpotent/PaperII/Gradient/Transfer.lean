module

public import QINilpotent.PaperII.Gradient.System

/-! Transfer from the universal row module to actual kernels. We
choose each family of kernels before specifying any solution or any
scale. Real parts suffice since the right hand sides are real. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Projected
open FiniteType OrthogonalAction

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : τ → κ × ι → ℝ)
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    (v : Basis ι ℝ V)

noncomputable def letters := fun j : ι => weakField (stratifiedLaw H) univ (i (v j))

omit [Fintype κ] [Fintype ι] [Fintype τ] [FiniteDimensional ℝ L] in
theorem word_letters (w : List ι) (U : Functional e univ) (φ : Kernel e) :
    word (letters H v) w U φ = U (transposeWord (stratifiedLaw H) (fun j => i (v j)) w φ) :=
  word_on_test (stratifiedLaw H) (fun j => i (v j)) w U φ

def Equations (U : κ → Functional e univ) (W : τ → Dual ℝ (Kernel e)) : Prop :=
  ∀ b φ, evaluate (letters H v) U (row A b) φ = (W b φ : ℂ)

theorem transfer_row {r : Row ι κ}
    (h : r ∈ consequences (range (row A) ∪ laws c)) (φ : Kernel e) (z : ℂ) :
    ∃ ψ : τ → Kernel e, ∀ U W, Equations A H v U W →
      (z * evaluate (letters H v) U r φ).re = ∑ b, W b (ψ b) := by
  classical
  unfold consequences at h
  induction h using Submodule.span_induction generalizing z with
  | zero => exact ⟨0,fun _ _ _ => by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨f,hf⟩ := h z
    obtain ⟨g,hg⟩ := k z
    refine ⟨f+g,fun U W eq => ?_⟩
    simp only [map_add,LinearMap.add_apply,mul_add,Complex.add_re,hf _ _ eq,hg _ _ eq,
      Pi.add_apply,Finset.sum_add_distrib]
  | smul a _ _ h =>
    obtain ⟨f,hf⟩ := h (z*a)
    refine ⟨f,fun U W eq => ?_⟩
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,hf _ _ eq]
  | mem _ hr =>
    obtain ⟨w,r,h,rfl⟩ := hr
    rcases h with ⟨b,rfl⟩|hl
    · let f := transposeWord (stratifiedLaw H) (fun j => i (v j)) w φ
      refine ⟨fun a => if a = b then z.re • f else 0,fun U W eq => ?_⟩
      rw [evaluate_word,word_letters,eq b,Finset.sum_eq_single b]
      · simp [f]
      · intro a _ ne
        simp [ne]
      · simp
    · refine ⟨0,fun U W _ => ?_⟩
      have step : central (letters H v) c :=
        (central_horizontal (stratifiedLaw H) H.triangular univ i).reindex v
      rw [evaluate_word,step.laws_zero U hl]
      simp

theorem transfer {m : ℕ} (hm : bound c m (range (row A))) (a : κ) {φ : Kernel e}
    (h : φ ∈ wordRange (stratifiedLaw H) (fun j => i (v j)) univ m) :
    ∃ ψ : τ → Kernel e, ∀ U W, Equations A H v U W → (U a φ).re = ∑ b, W b (ψ b) := by
  unfold wordRange at h
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,fun _ _ _ => by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨f,hf⟩ := h
    obtain ⟨g,hg⟩ := k
    refine ⟨f+g,fun U W eq => ?_⟩
    simp only [map_add,Complex.add_re,hf _ _ eq,hg _ _ eq,Pi.add_apply,Finset.sum_add_distrib]
  | smul r _ _ h =>
    obtain ⟨f,hf⟩ := h
    refine ⟨r • f,fun U W eq => ?_⟩
    simp only [map_smul,Complex.smul_re,hf _ _ eq,Pi.smul_apply,Finset.smul_sum]
  | mem _ hr =>
    obtain ⟨w,hw,φ,rfl⟩ := hr
    obtain ⟨ψ,hψ⟩ := transfer_row A H v (hm w hw.ge a) φ 1
    refine ⟨ψ,fun U W eq => ?_⟩
    simpa only [one_mul,evaluate_term,word_letters] using hψ U W eq

end Projected
end QINilpotent.PaperII
