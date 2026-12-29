module

public import QINilpotent.PaperI.ExteriorRow.Span

/-! Paper I §16, le:rowkernel. The three infimum assertions are accompanied
by their strict-above versions for use on later lists. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {T : Triple U ℝ}

structure RowKernel (A : Ordered.Diagonal T ι) (J : Subgroup G)
    (over : Submodule ℝ U → Subgroup G) (w : Dual ℝ U → G → ENNReal → ℝ) : Prop where
  on_row : ∀ j, ∀ t : ℝ, sigma A J w j < t → PowerOn (over (A.x j).ker) (w (A.x j)) t
  on_both : ∀ j, let s := sigma A J w j
    ∀ t : ℝ, s/(1+s) < t → PowerOn (over (both A j)) (w (A.x j)) t
  measured : ∀ j, ∀ t : ℝ, 2/3 < t → PowerOn (over (both A j)) (w (A.p j)) t
  equal : ∀ j, threshold (PowerOn (over (A.x j).ker) (w (A.x j))) = sigma A J w j
  smaller : ∀ j, let s := sigma A J w j
    threshold (PowerOn (over (both A j)) (w (A.x j))) ≤ s/(1+s)
  other : ∀ j, threshold (PowerOn (over (both A j)) (w (A.p j))) ≤ 2/3

include Q C h mom

theorem row_kernel :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T ι), Inside T (b.D C) J w →
    RowKernel A J (b.DOver V C) w := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w J A ins
  have B₀ := inner_bounds (D := D) C h mom I V hn
  let over := b.DOver V C
  have len (F : Submodule ℝ U) (l : Dual ℝ U) : Length (over F) (w l) :=
    sub_length (B₀.length l) (fun _ hg => hg.1)
  have rays := row_rays Q C h mom I V hn p kill A ins
  have full (j : ι) (t : ℝ) (ht : sigma A J w j < t) :
      PowerOn (over (A.x j).ker) (w (A.x j)) t := by
    obtain ⟨Y,hY⟩ := b.marking_onto V (A.s j)
    have h₀ := ins.nonneg A j
    have hs : Y.val ∈ FirstMap.over (avg θ) V T.first := by
      refine ⟨Y.property,?_⟩
      change FirstMap.marking (avg θ) V Y ∈ T.first
      rw [hY]
      exact A.s_mem _
    apply extend_power A j C (C.exp_mem (b.over_closed V _)) (len _ _) Y.property hY
      (h₀.trans ht.le) (((ins.single A j).above ht).ray (C.exp_mem (b.over_closed V T.first))
        hs (h₀.trans ht.le))
    intro X hx
    exact (rays j X hx).2 t ((div_le_self h₀ (by linarith)).trans_lt ht)
  have small (j : ι) (t : ℝ) (ht : sigma A J w j/(1+sigma A J w j) < t) :
      PowerOn (over (both A j)) (w (A.x j)) t := by
    have h₀ := ins.nonneg A j
    exact (len _ _).intrinsic (C := C) (C.exp_mem (b.over_closed V _))
      (le_trans (by positivity) ht.le) fun X hx => (rays j X hx).2 t ht
  have other (j : ι) (t : ℝ) (ht : 2/3 < t) : PowerOn (over (both A j)) (w (A.p j)) t :=
    (len _ _).intrinsic (C := C) (C.exp_mem (b.over_closed V _)) (by linarith)
      fun X hx => (rays j X hx).1 t ht
  refine ⟨full,small,other,?_,?_,fun j => Height.bound (by norm_num) (other j)⟩
  · intro j
    have sub : J ≤ over (A.x j).ker := fun g hg => ⟨hg.1,(A.first _).mp hg.2 j⟩
    have h₀ := ins.nonneg A j
    have v := group_height (by norm_num : (0:ℝ) ≤ 1) (full j 1 (by linarith [ins.fifth A j]))
    exact le_antisymm (Height.bound h₀ (full j)) (v.entails fun _ _ hp => hp.restrict sub)
  intro j
  have h₀ := ins.nonneg A j
  exact Height.bound (div_nonneg h₀ (by linarith)) (small j)

end Exterior

end QINilpotent.PaperI
