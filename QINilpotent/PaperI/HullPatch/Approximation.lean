module

public import QINilpotent.PaperI.HullPatch.Realise
public import QINilpotent.PaperI.HullPatch.Bound

/-! Uniform smoothing for an arbitrary collection of based quasi-isometries. The maps need not be measurable. Only point values on a separated net enter the construction. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

open Geometry

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} {K : ℕ} (law : smoothLaw e) (out : smoothLaw d)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1:G)) (r₀ : IsCompact R) (r₁ : R ∈ 𝓝 (1:H))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem Atlas.Fits.rebase {A : Atlas L M} {f : G → H} (h : A.Fits e d f) (x : G) :
    A.Fits e d (rebased f x) := by
  intro g
  obtain ⟨p,hp⟩ := h (x*g)
  refine ⟨p,fun t ht => ?_⟩
  rw [rebased_diff,← mul_assoc]
  exact hp t ht

include law out b₁ r₀ r₁ in
theorem approximate (K : ℕ) :
    ∃ (A : Atlas L M) (J : ℕ) (σ : (G → H) → G → H), ∀ f, WordQI B R K f →
      (∀ x, (f x)⁻¹ * σ f x ∈ R^J ∧ (σ f x)⁻¹*f x ∈ R^J) ∧
      ∀ x, A.Fits e d (rebased (σ f) x) ∧
        WordQI B R (enlarged K J) (rebased (σ f) x) := by
  let _ := IsWellOrder.linearOrder (@WellOrderingRel G)
  obtain ⟨N⟩ := grid_exists e
  obtain ⟨n,reach⟩ := compact_word e b₁ N.compact
  let A := N.atlas d r₀ n K
  let _ := A.compact_param
  let U := range (fun p : A.Param => d.exp (Atlas.offset e d p))
  have hU : IsCompact U := isCompact_range (d.exp.continuous.comp (Atlas.cont_offset law out))
  obtain ⟨J,hJ⟩ := compact_word d r₁ (hU.union hU.inv)
  refine ⟨A,J,N.interpolate d,fun f hf => ?_⟩
  have close (x : G) : (f x)⁻¹ * N.interpolate d f x ∈ R^J ∧
      (N.interpolate d f x)⁻¹*f x ∈ R^J := by
    obtain ⟨p,hp,_⟩ := N.all_sites d r₀ reach hf x
    have hu : (f x)⁻¹*N.interpolate d f x ∈ U := ⟨p,hp.symm⟩
    exact ⟨hJ (Or.inl hu),hJ (Or.inr (by simpa only [mul_inv_rev,inv_inv] using Set.inv_mem_inv.mpr hu))⟩
  refine ⟨close,fun x => ⟨(N.fits d r₀ reach hf).rebase x,?_⟩⟩
  exact adjust_qi (mem_of_mem_nhds b₁) (mem_of_mem_nhds r₁) hf close x

end QINilpotent.PaperI.Hull
