module

public import QINilpotent.PaperI.ListTransfer.Positive

/-! The positive maximal and square estimates for an arbitrary compact
set in list coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν]
    (hS : S.Strong) (P : Spatial S) (H : Control σ e ν R N)
variable [IsProbabilityMeasure μ] [IsInvInvariant ν] {p : ℝ≥0∞}
    [T2Space G] {a : Finset ℕ} {u : ℕ → Hilbert μ} {x : Hilbert μ}
    {z : ℕ → ℤ} {U : Ω → ℝ}

variable {K : Set G} {B : Ω → ℝ}

include hS P

include H in
theorem Control.max_compact (hK : IsCompact K) (m : PolyMoments μ B) :
    ∃ U, PolyMoments μ U ∧ ∀ i : ℤ, ∀ᵐ ω ∂μ, Real.sqrt
      ((∫ g in K, S.T (σ.act i g) (asVector m.all.sq) ∂ν : Hilbert μ) ω) ≤ U ω := by
  obtain ⟨d,W,hw,c⟩ := H.average hS P hK
  obtain ⟨V,hV,a⟩ := H.majorant hS P (asVector_poly m.sq)
  refine ⟨_,(PolyMoments.const (μ := μ) (1 : ℝ)).add (hV.scale W),fun i => ?_⟩
  have pos := asVector_pos m.all.sq (fun _ => sq_nonneg _)
  let y := ∫ g in K, S.T (σ.act i g) (asVector m.all.sq) ∂ν
  have nn : 0 ≤ y := integral_nonneg fun _ => P.nonneg _ pos
  filter_upwards [a H.regular (i+d),(Lp.coeFn_le _ _).mpr (c i pos),
    Lp.coeFn_smul W (σ.kernel ν hS H.k (i+d) (asVector m.all.sq)),(Lp.coeFn_nonneg _).mpr nn]
    with ω ho e k r
  apply (root_le (y ω)).trans
  apply add_le_add le_rfl
  rw [abs_of_nonneg r]
  apply e.trans
  rw [k,Pi.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ho) hw

variable (h : Shrinks σ e D ρ) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
include h law hν

theorem Shrinks.max_compact (hK : IsCompact K) (m : PolyMoments μ B) :
    ∃ U, PolyMoments μ U ∧ ∀ i : ℤ, ∀ᵐ ω ∂μ, Real.sqrt
      ((∫ g in K, S.T (σ.act i g) (asVector m.all.sq) ∂ν : Hilbert μ) ω) ≤ U ω := by
  obtain ⟨_,_,_,_,⟨A⟩⟩ := h.control law hν 0 0
  exact A.max_compact hS P hK m

theorem Shrinks.square_compact (hK : IsCompact K) (hz : Function.Injective z)
    {B : ℕ → Ω → ℝ} (m : Square μ B) :
    Square μ (fun n ω => Real.sqrt
      ((∫ g in K, S.T (σ.act (z n) g) (asVector (m.all n).sq) ∂ν : Hilbert μ) ω)) := by
  obtain ⟨_,_,_,_,⟨A⟩⟩ := h.control law hν 0 0
  exact A.square_compact hS P hK hz m

theorem Shrinks.square_truncated (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (hz : StrictMono z) (m : ∀ n, HasMoments μ (u n : Ω → ℝ))
    (hU : PolyMoments μ U)
    (hu : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range n, |u j ω| ≤ U ω) :
    Square μ (fun n => (σ.kernel ν hS f (z n) (∑ j ∈ Finset.range (n+1), u j) : Ω → ℝ)) := by
  obtain ⟨_,_,r,w,⟨A⟩⟩ := h.control law hν R N
  exact A.square_truncated hS P (hf.mono r w) hm hz m hU hu

theorem Shrinks.square (hf : Regular e R N f) (hz : Function.Injective z)
    (m : Square μ (fun n => (u n : Ω → ℝ))) :
    Square μ (fun n => (σ.kernel ν hS f (z n) (u n) : Ω → ℝ)) := by
  obtain ⟨_,_,r,w,⟨A⟩⟩ := h.control law hν R N
  exact A.square hS P (hf.mono r w) hz m

theorem Shrinks.single (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (hz : Function.Injective z) (mx : PolyMoments μ (x : Ω → ℝ)) :
    Square μ (fun n => (σ.kernel ν hS f (z n) x : Ω → ℝ)) := by
  obtain ⟨_,_,r,w,⟨A⟩⟩ := h.control law hν R N
  exact A.single hS P (hf.mono r w) hm hz mx

end QINilpotent.PaperI.Transfer
