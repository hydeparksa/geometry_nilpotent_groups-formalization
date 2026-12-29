module

public import QINilpotent.PaperI.AuditCuts.Common
public import QINilpotent.PaperI.ChoiceMark.Ordinary
public import QINilpotent.PaperI.ChoiceTuple.Theorem

/-! Paper I §21. Scalar projections and a functional on an arbitrary common domain of real sequences. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}

theorem projection_space {M : ℕ → Space S}
    (h : ScalarCuts e S (fun j => (M j).P)) : h.space = M := by
  funext j
  have aux {A B : Space S} (e : A.W = B.W) : A = B := by
    cases A
    cases B
    cases e
    rfl
  apply aux
  ext v
  rw [h.mem]
  exact ⟨fun q => q ▸ (M j).mem v, (M j).eq⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
theorem projection_range (M : Space S) : M.P.toLinearMap.range = M.W := by
  ext x
  exact ⟨fun ⟨y,h⟩ => h ▸ M.mem y,fun h => ⟨x,M.eq h⟩⟩

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
namespace Entry

noncomputable def sequence (d : Entry e S W) (h : ScalarCuts e S P) (j : ℕ) :=
  d.constant + d.field (h.space j)

/-- All scalar coordinates use a single extension, possibly defined only on a subspace. -/
def PartialValue (d : Entry e S W) (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) (y : W) : Prop :=
  ∃ (h : ScalarCuts e S P) (U : Submodule ℝ (ℕ → ℝ)) (F : U →ₗ[ℝ] ℝ), converging ≤ U ∧
    (∀ (a : U) r, Tendsto (a : ℕ → ℝ) atTop (𝓝 r) → F a = r) ∧
    ∃ dom : ∀ l : Dual ℝ W, (fun j => l (d.sequence h j)) ∈ U,
      ∀ l, l y = F ⟨_,dom l⟩

variable [FiniteDimensional ℝ W] (d : Entry e S W) {y : W}

theorem partial_iff (h : ScalarCuts e S P) : d.PartialValue P y ↔
    ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧ d.value h.space Λ = y := by
  constructor
  · rintro ⟨h',U,F,u,q,dom,a⟩
    obtain ⟨Λ,ag,ex⟩ := extend_limit U F u q
    refine ⟨Λ,ex,(evalEquiv ℝ W).injective (LinearMap.ext fun l => ?_)⟩
    change l (d.value h.space Λ) = l y
    rw [d.value_on Λ ex,a]
    exact ag ⟨_,dom l⟩
  rintro ⟨Λ,ex,rfl⟩
  exact ⟨h,⊤,Λ.comp (Submodule.subtype ⊤),le_top,
    fun a r t => ex _ r t,fun _ => Submodule.mem_top,fun l => d.value_on Λ ex l⟩

end Entry

end QINilpotent.PaperI.Choices
