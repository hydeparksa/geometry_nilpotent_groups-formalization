module

public import QINilpotent.PaperI.UniqueRows.Data

/-! In the quotient killing the passive brackets, the ordinary second marking converges without a choice of extension. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise
open OneThird

open PaperII Detection Geometry Estimates Transfer Areas Measure Powers OneThird
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    {Z : Change e S d} (h : F.Marked e S Z.θ) (mom : ∀ t, PolyMoments μ (rep (Z.θ t)))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [FiniteDimensional ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (O : Ordinary d Y₁ Y₂)

set_option maxHeartbeats 800000 in
theorem unique_row :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U)
      (_least : F.Least e S I.toSubmodule) (_hz : Cocycle.Realising I.toSubmodule Z)
      (P : Piece (third I) (Detection.fourth I) W) (l : Dual ℝ Y₂),
      (∀ a ∈ (tensor V P.p).first, ∀ b, l (O.q ⁅V.s a,V.s b⁆) = 0) →
      ∀ a : L, ∃ t : ℝ, ∀ R : ℕ → Space S, Common e R →
        ∀ z, (∀ j, Plain e (R j) (Z.original O) (z j)) →
          Tendsto (fun j => l (Z.qseq O z j a)) atTop (𝓝 t) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V least hz P l kill a
  obtain ⟨f,n,A,ker,active,win⟩ :=
    regular_data Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz P
  let T := Piece.standard (third_le I)
  let m := l.comp (O.q.comp T.s)
  have he : ∀ u, (∀ i, A.x i u = 0) → ∀ v, m (beta V T u v) = 0 := by
    intro u hu v
    rw [show m _ = l (O.q.comp T.s (beta V T u v)) from rfl,
      compatible V T O.p O.q O.γ O.kill O.br]
    have eq := kill u ((ker _).mpr hu) v
    change l (O.q (d.ad _ _)) = 0 at eq
    rw [O.br] at eq
    exact eq
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have mc := (hz.changed D h Q).mc D C
  refine ⟨l (O.q (Z.A a)) + (1/2:ℝ) * ∑ i, ∑ k,
    Threshold.limit e S a (eta V.p Z.ψ a (A.x i)) (eta V.p Z.ψ a (A.x k)) *
      m (beta V T (A.u i) (A.u k)),fun R hR z hZ => ?_⟩
  have ht := regular_limit h.stationary C.smooth mc hn V T hR A h.acts.spatial h.strong
    active win m he a
  have diff := Z.le_gaugemark O h.stationary (mc.rho_zero h.stationary C.smooth hn V O.p O.kill)
    (hn.project V O.p O.kill) hR (mc.solves h.stationary C.smooth hn V hR) (beta V T) (O.q.comp T.s)
    (compatible V T O.p O.q O.γ O.kill O.br) (hz.centre O.p O.kill) hZ a l
  simp only [map_add] at diff
  simpa only [m,MC.correction,LinearMap.comp_apply,sub_sub_cancel,sub_zero] using!
    (ht.const_add (l (O.q (Z.A a)))).sub diff

end QINilpotent.PaperI.Ambiguity
