module

public import QINilpotent.PaperI.ListInside.Shifted

/-! Arbitrary compact tests for a family dominated before translation.
The exceptional set may depend on the test and on the translating element. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates
open Areas (paired shifted shifted_cont)

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsHaarMeasure ν] [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} {x : Hilbert μ} {u : ℕ → Hilbert μ}
    {f : ℕ → G → Hilbert μ} {D ρ : ℝ}
variable [IsInvInvariant ν] (hS : S.Strong) (P : Spatial S)
    (h : Shrinks σ e D ρ) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

namespace Shrinks

include hS P h law hν

theorem tested_cover {v : Family e μ}
    (b : ∀ K : Set L, IsCompact K →
      ∃ (E : Set G) (m : ℕ) (u : ℕ → Hilbert μ), IsCompact E ∧
        Square μ (fun n => (u n : Ω → ℝ)) ∧ (∀ n, 0 ≤ u n) ∧
        ∀ φ : Kernel e, Supported K φ → SmallTest m 1 φ → ∀ n : ℕ,
          ∃ F : G → Hilbert μ, Integrable F ν ∧ (∀ g ∉ E, F g = 0) ∧
          (∀ g ∈ E, |F g| ≤ S.T (σ.act n g) (u n)) ∧ v n φ = ∫ g, F g ∂ν) :
    Tested (Square μ) (ν.map e.exp.symm) 0 v := by
  intro K hK
  obtain ⟨E,m,u,hE,sq,pos,a⟩ := b K hK
  obtain ⟨_,_,_,_,⟨A⟩⟩ := h.control law hν 0 0
  obtain ⟨d,W,_,c⟩ := A.cover hS P hE
  have inj : Function.Injective (fun n : ℕ => (n : ℤ) + d) :=
    fun _ _ he => Int.ofNat_injective (add_right_cancel he)
  refine ⟨m,_,(A.square hS P A.regular inj sq).scale W,fun φ hs _ sm n => ?_⟩
  obtain ⟨F,hi,out,q,eq⟩ := a φ hs sm n
  let y := σ.kernel ν hS A.k (n+d) (u n)
  have he := c n (pos n) hi out q
  filter_upwards [(Lp.coeFn_le _ _).mpr he,Lp.coeFn_abs (∫ g, F g ∂ν : Hilbert μ),
    Lp.coeFn_smul W y] with ω ho e k
  rw [eq]
  exact e.ge.trans (ho.trans_eq k)

theorem tested_all (m : Square μ (fun n => (u n : Ω → ℝ))) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 0
      (paired ν (fun n => shifted σ S (u n) n) (fun n => shifted_cont σ hS _ n)) := by
  apply h.tested_cover hS P law hν
  intro K hK
  have a : Square μ (fun n => ((|u n| : Hilbert μ) : Ω → ℝ)) :=
    m.abs.congr fun n => (Lp.coeFn_abs (u n)).symm
  refine ⟨e.exp '' K,0,fun n => |u n|,hK.image e.exp.continuous,a,fun n => abs_nonneg _,
    fun φ hs sm n => ?_⟩
  refine ⟨_,pair_int ν _ (shifted_cont σ hS (u n) n) φ,?_,?_,rfl⟩
  · intro g hg
    have out : e.exp.symm g ∉ tsupport (value φ) :=
      fun x => hg ⟨_,hs x,e.exp.apply_symm_apply _⟩
    have z := image_eq_zero_of_notMem_tsupport out
    rw [value,e.exp.apply_symm_apply] at z
    rw [z,zero_smul]
  intro g _
  have q : |φ.val g| ≤ 1 := by
    simpa only [norm_iteratedFDeriv_zero,value,e.exp.apply_symm_apply,Real.norm_eq_abs]
      using sm 0 le_rfl (e.exp.symm g)
  rw [abs_smul_eq,shifted,P.abs]
  exact smul_le_of_le_one_left (P.nonneg _ (abs_nonneg _)) q

end Shrinks

end QINilpotent.PaperI.Transfer
