module

public import QINilpotent.PaperI.InnerScaling.Compare

/-! The subgroup hypotheses from attainment and common cuts. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {θ : L →ₗ[ℝ] Values H (Hilbert μ)} {N : LieIdeal ℝ H}
    (hn : Attains N θ)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    (hS : Stationary S) (h : MC e S θ) {B : ℕ → Space S} (hB : Common e B)
    {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg θ) N)

include hn in
omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] in
theorem inner_velocity (x : L) (hx : x ∈ FirstMap.inner (avg θ) N) :
    ∀ᵐ ω ∂μ, rep (θ x) ω ∈ N := by
  filter_upwards [hn x,split_real (θ x)] with ω hw eq
  rw [eq]
  exact N.add_mem (show avg θ x ∈ N from hx) hw

include b in
omit [FiniteDimensional ℝ L] in
theorem inner_surjective (y : H) (hy : y ∈ N) :
    ∃ a : FirstMap.inner (avg θ) N, y - mean μ (θ a.val) ∈ second N := by
  obtain ⟨x,hx⟩ := b.onto y
  have ha := N.sub_mem hy (second_le N hx)
  rw [sub_sub_cancel] at ha
  exact ⟨⟨x,ha⟩,hx⟩

include hS h hn hB

theorem inner_centred (a : FirstMap.inner (avg θ) N) (l : Dual ℝ H)
    (hl : ∀ x ∈ second N, l x = 0) : fluct (θ a.val) l ∈ (Space.fixed S (b.D C)).Wᗮ := by
  let V := Piece.standard (second_le N)
  have he : fluct (θ a.val) l = eta V.p θ a.val (l.comp V.s) :=
    (hn a.val).row (f := l) (g := (l.comp V.s).comp V.p)
      (fun x hx => (V.descend l hl x hx).symm)
  rw [he]
  exact ((Space.fixed S (b.D C)).W.starProjection_apply_eq_zero_iff.mp
    (h.conditional hS C.smooth hn V hB C b a.property _))

end QINilpotent.PaperI.Scaling
