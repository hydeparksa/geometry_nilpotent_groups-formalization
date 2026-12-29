module

public import QINilpotent.PaperI.MaximalJoint.Common

/-! The actual §16 inputs. The estimate in the passive subgroup holds on the first kernel of every maximal scalar measurement. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Transport Kernels Upper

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
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

set_option maxHeartbeats 800000 in
theorem inside_of_least :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U)
      (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z)
      (P : Piece (third I) (Detection.fourth I) W),
    let T := tensor V P.p
    let b := hz.firstMap D C h I rfl
    let N := FirstMap.inner (avg Z.ψ) I
    ∀ q : Dual ℝ W, Maximal T q →
      let t := tensor V (q.comp P.p)
      let w := fun l => errorSize V l e S Z.ψ
      let J := b.DOver V C t.first
      Central I ∧ (∀ a x, V.act (avg Z.ψ) a x ∈ t.first) ∧
      (∀ X ∈ FirstMap.over (avg Z.ψ) V t.first, ∀ Y ∈ derived e N, e.ad X Y = 0) ∧
      (∀ y ∈ I, V.p y ∈ t.first → ∀ z ∈ Mark.second I, ⁅y,z⁆ = 0) ∧
      (∃ n : ℕ, Nonempty (Ordered.Diagonal t (Fin n))) ∧
      Exterior.Inside t (b.D C) J w ∧
      ∃ f : Flag.Frame t (Fin (finrank ℝ U)), GroupPowers e N (V.p.comp (avg Z.ψ)) f w (b.D C) J := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V least hz P T b N q hq t w J
  obtain ⟨central,all⟩ :=
    common_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz P
  obtain ⟨eq,ref,commute⟩ := all q hq
  have act := hz.changed D h Q
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  have read : Reading I (q.comp P.p) (avg Z.ψ) :=
    ⟨kills_fourth P q,fun a z hz => by rw [central _ z hz,map_zero]⟩
  obtain ⟨data,image,_⟩ :=
    scalar_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz _ read
  obtain ⟨f⟩ := Flag.frame t
  have powers := th_powers D Q h.acts hz.log act C poly reg b₀ b₁ cpt r₁ qi hc one
    I V hn (q.comp P.p) read.kill f
  rw [← eq] at ref commute
  refine ⟨central,image,commute,fun y hy => (ref _ hy).mp,data.diagonal,?_,f,powers⟩
  obtain ⟨n,⟨A⟩⟩ := data.diagonal
  exact ⟨data.rad,data.rates,final_inner Q C act poly (hc.adjust Q hz.log)
    I V hn _ read.kill f powers commute A⟩

end QINilpotent.PaperI.OneThird
