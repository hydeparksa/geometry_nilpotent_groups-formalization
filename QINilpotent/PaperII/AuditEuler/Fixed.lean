module

public import QINilpotent.PaperII.AuditEuler.Isolate

/-! A nontrivial invariant homology class has an invariant homogeneous representative modulo the boundaries in some positive degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Positive
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}
    (h : Positive B W A)

def Fixed : Prop :=
  ∃ (n k : ℕ) (x : Chain L (n+1)), x ∈ h.piece n k ∧
    x ∈ (A.chains (n+1)).fixed ∧ boundary B n x = 0 ∧
    x ∉ LinearMap.range (boundary B (n+1))

theorem exchange (g : C) (r : ℝ) (x : Chain L n) :
    pushChain (h.scale r) _ (pushChain (A.act g) _ x) =
      pushChain (A.act g) _ (pushChain (h.scale r) _ x) := by
  apply ContinuousLinearMap.ext
  intro α
  apply congrArg x
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg α
  exact funext fun i => h.equivariant g r (v i)

theorem stable (n : ℕ) (x : Chain L (n+1))
    (p : x ∈ (A.chains (n+1)).fixed ⊓ LinearMap.ker (boundary B n)) :
    pushChain (h.scale 2) _ x ∈ (A.chains (n+1)).fixed ⊓ LinearMap.ker (boundary B n) := by
  constructor
  · intro g
    have q : pushChain (A.act g) _ x = x := p.1 g
    change pushChain (A.act g) _ _ = _
    rw [← h.exchange,q]
  apply LinearMap.mem_ker.mpr
  rw [boundary_natural (h.scale_lie 2),LinearMap.mem_ker.mp p.2,map_zero]

variable [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

theorem red_euler (u : A.eulerIntegral μ ≠ 1) : h.Fixed := by
  obtain ⟨n,_,x,hx,c,b⟩ := h.complex.test μ u
  obtain ⟨k,y,p,⟨a,d⟩,e⟩ := h.outside (h.stable n) (x := x)
    (U := LinearMap.range (boundary B (n+1))) ⟨hx,LinearMap.mem_ker.mpr c⟩ b
  exact ⟨n,k,y,p,a,LinearMap.mem_ker.mp d,e⟩

include μ in
theorem fixed_vector (u : ∀ k, ∃ v : L, v ≠ 0 ∧ A.act k v = v) : h.Fixed :=
  h.red_euler μ ((A.vanishes μ u).symm ▸ zero_ne_one)

end QINilpotent.PaperII.Audit.Positive
