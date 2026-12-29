module

public import QINilpotent.PaperI.UpperTwo.Physical

/-! Strict gains on both flows over nested passive subspaces, using a common exponent for the two quotients. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
include Q C h mom

theorem pair_rays {P R : Submodule ℝ U} (le : P ≤ R) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let τ := Loops.tau V p
    let F₀ := residual S θ V C b
    ∀ (A : Diagonal T ι),
    HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common) w →
    R ≤ T.first → F₀ P ≤ orth τ (P ⊔ F₀ R) →
    ∀ X ∈ FirstMap.over (avg θ) V P, ∀ Y ∈ FirstMap.over (avg θ) V R,
    RayGain e (w (τ.flip (V.p (avg θ Y)))) X ∧ RayGain e (w (τ.flip (V.p (avg θ X)))) Y := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T b w τ F₀ A rates sub zero X hx Y hy
  have bound := inner_bounds (D := D) C h mom I V hn
  have gain (B : Submodule ℝ U) : ModGain (b.DOver V C B) w (F₀ B) :=
    (bound.rows.restrict (show b.DOver V C B ≤ b.D C from fun _ hg => hg.1)).remaining_gain
  obtain ⟨r,hr,hr',large⟩ := gain P
  obtain ⟨s,_,hs',small⟩ := gain R
  let q := 1 - (1 - max r s) / 10
  have lt := max_lt hr' hs'
  have lr := le_max_left r s
  have ls := le_max_right r s
  have hq : 8/9 < q := by unfold q; linarith
  have hq' : q < 1 := by unfold q; linarith
  let Z : Bool → L := fun i => cond i Y X
  have Zmem : ∀ j, Z j ∈ FirstMap.over (avg θ) V T.first := by
    rintro (_|_)
    · exact ⟨hx.1,sub (le hx.2)⟩
    exact ⟨hy.1,sub hy.2⟩
  have hv := physical_two Q C h mom Z hq hq' (residual_mono (S := S) V C b le)
    I V hn p kill A rates Zmem (zero.trans (orth_mono le_sup_right))
    (fun _ hi => mem_orth.mp (zero hi) _ (Submodule.mem_sup_left hx.2))
    (fun l hl => ((large l hl).raise (show r ≤ 2*q-1 by unfold q; linarith)).ray
      (C.exp_mem (b.over_closed V P)) hx (by linarith))
    (fun l hl => ((small l hl).raise (show s ≤ 2*q-1 by unfold q; linarith)).ray
      (C.exp_mem (b.over_closed V R)) hy (by linarith))
  exact ⟨hv true,hv false⟩

end QINilpotent.PaperI.Upper
