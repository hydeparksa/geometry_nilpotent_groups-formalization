module

public import QINilpotent.PaperI.AreaAffine.Bounded

/-! A single square majorant for the pairings against a bounded test family. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {φ : Kernel e} {B : Set G}

theorem translated_tests (law : smoothLaw e) (hB : IsCompact B) (φ : Kernel e) :
    BoundedTests B (fun g => translate law g φ) := by
  obtain ⟨K,hK,hs⟩ := translate_support law hB φ
  refine ⟨⟨K,hK,hs⟩,fun b => ?_⟩
  let f (x y : L) := φ.val (e.exp y * e.exp x)
  have hc : ContDiff ℝ ∞ (Function.uncurry f) :=
    (law.pair (test_smooth φ)).comp (contDiff_snd.prodMk contDiff_fst)
  let a := fun g : G => e.exp.symm g⁻¹
  have ha : Continuous a := e.exp.symm.continuous.comp continuous_inv
  choose D hD using partial_jet_bound hc hK (hB.image ha)
  obtain ⟨C,hC⟩ := ((Set.finite_Iic b).image D).bddAbove
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),fun g hg =>
    SmallTest.of_support (hs g hg) (by positivity) (fun j hj x hx => ?_)⟩
  have eq : value (translate law g φ) = fun z => f z (a g) := by
    funext z
    simp [value,translate_val,f,a]
  rw [eq]
  exact (hD j x hx (a g) (mem_image_of_mem a hg)).trans
    ((hC (mem_image_of_mem _ hj)).trans (le_max_right _ _))

omit [IsTopologicalGroup G] in
theorem UniformTests.family {X : Type*} {A : Set X} {f : X → Kernel e}
    {T : Submodule ℝ (Kernel e)} {w : Family e μ} (h : UniformTests T w)
    (hf : BoundedTests A f) (ht : ∀ x ∈ A, f x ∈ T) :
    ∃ M : ℕ → Hilbert μ, Squares M ∧ ∀ g ∈ A, ∀ n : ℕ, |w n (f g)| ≤ M n := by
  obtain ⟨K,hK,hs⟩ := hf.support
  obtain ⟨b,M,hM,hb⟩ := h.bound hK
  obtain ⟨C,hC,hc⟩ := hf.bound b
  exact ⟨_,hM.smul C,fun g hg => hb _ (ht g hg) (hs g hg) C hC (hc g hg)⟩

end QINilpotent.PaperI.Areas
