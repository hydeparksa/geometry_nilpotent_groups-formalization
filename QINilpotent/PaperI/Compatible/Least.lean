module

public import QINilpotent.PaperI.Compatible.Simultaneous

/-! Read the second component of the actual §17 lift using the same scalar extension. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) {c : ℕ} (C : CentralFiltration e c) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → F t = a)

include correct in
theorem MC.intrinsic_lift (strong : S.Strong) (hc : Central N)
    (hv : Vanishes e (h.omega hS C.smooth hn V hP))
    (dims : finrank ℝ L = finrank ℝ H) (first : ∀ y : H, ∃ x, y - avg ψ x ∈ layer H 1) :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∃ B : L ≃ₗ⁅ℝ⁆ H, h.Matches hS C.smooth hn V T hP F B.toLinearEquiv.toLinearMap := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _
  let M := (⊤ : Submodule ℝ (ℕ → ℝ))
  let q := fun j => T.p.comp (avg ψ) + h.correction hS C.smooth hn V T hP j
  have converge (x : L) (f : Dual ℝ W) : Tendsto (fun j => f (T.p (avg ψ x) +
      T.p (T.s (h.correction hS C.smooth hn V T hP j x))) - f (q j x)) atTop (𝓝 0) := by
    simp only [q,LinearMap.add_apply,LinearMap.comp_apply,T.inv,sub_self]
    exact tendsto_const_nhds
  obtain ⟨B,hb,hq⟩ := h.after_cycles hS C hn V T hP strong M (F.comp M.subtype) le_top
    (fun t a => correct t a) T.p q (fun _ _ => Submodule.mem_top) hc hv dims first T.kill converge
  refine ⟨B,fun x => ⟨hb x,fun l => ?_⟩⟩
  have he : l (T.p (B x)) = F (fun j => l (q j x)) := hq x l
  have he' : (fun j => l (q j x)) =
      (fun _ : ℕ => l (T.p (avg ψ x))) +
        (fun j => l (h.correction hS C.smooth hn V T hP j x)) :=
    funext fun _ => map_add _ _ _
  change l (T.p (B x - avg ψ x)) = _
  rw [map_sub,map_sub,he,he',map_add,correct _ _ tendsto_const_nhds,add_sub_cancel_left]

end QINilpotent.PaperI.Mark
