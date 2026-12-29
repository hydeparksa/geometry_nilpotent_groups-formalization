module

public import QINilpotent.PaperI.HullEndpoint.Marked

/-! The regular ergodic hull of a word quasi-isometry, with the pointwise controls used in the inner comparison. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Geometry

universe u
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H}
variable [FiniteDimensional ℝ M] {c m : ℕ} (C : CentralFiltration e c) (D : CentralFiltration d m)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1:G)) (r₀ : IsCompact R) (r₁ : R ∈ 𝓝 (1:H))

include C D b₀ b₁ r₀ r₁

theorem Family.ergodic (T : Family e d B R) (hne : T.carrier.Nonempty) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F : Cocycle μ G d) (S : Action G (Hilbert μ)) (θ : L →ₗ[ℝ] Values M (Hilbert μ)),
      F.Marked e S θ ∧ (∀ a, PolyMoments μ (rep (θ a))) ∧
      (∀ Q : Split D, UniformFirst e (ordinary F (Q.project 0))) ∧
      (∀ ω, WordQI B R T.constant (originalMap F ω)) ∧ OnCompacts μ F.b ∧
      (∀ ω, F.b 1 ω = 0) ∧ F.Joint ∧
      ∀ ω, originalMap F ω ∈ T.carrier := by
  obtain ⟨Ω,tΩ,co,sep,cnt,⟨π⟩⟩ := Family.model.{u,_,_,_,_} T
  let _ := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  have : Nonempty Ω := ⟨π.symm ⟨hne.choose,hne.choose_spec⟩⟩
  have : Group.IsNilpotent G := Cuts.nilpotent C
  obtain ⟨μ,hμ,inv,erg⟩ := (T.motion π).ergodic_probability
  obtain ⟨θ,hθ,mom⟩ := T.marked C D b₀ b₁ r₀ r₁ π inv erg
  refine ⟨Ω,_,μ,hμ,T.data π inv,inv.koopman,θ,hθ,mom,
    fun Q => T.regular π inv D _ Q.ordinary.kill,T.word π inv,T.bounded π inv,
    T.log_zero π,T.joint π inv,fun ω => ?_⟩
  change (T.data π inv).map ω ∈ T.carrier
  rw [T.data_map π inv]
  exact (π ω).property

theorem stationary_word {K : ℕ} {f : G → H} (h : WordQI B R K f) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F : Cocycle μ G d) (S : Action G (Hilbert μ)) (θ : L →ₗ[ℝ] Values M (Hilbert μ))
      (J : ℕ),
      F.Marked e S θ ∧ (∀ a, PolyMoments μ (rep (θ a))) ∧
      (∀ Q : Split D, UniformFirst e (ordinary F (Q.project 0))) ∧
      (∀ ω, WordQI B R J (originalMap F ω)) ∧ OnCompacts μ F.b ∧
      (∀ ω, F.b 1 ω = 0) ∧ F.Joint := by
  obtain ⟨T,_,u,_,he⟩ := regular_family C.smooth D.smooth b₀ b₁ r₀ r₁
    (fun _ : Unit => f) (fun _ => h)
  have ne : T.carrier.Nonempty := by
    rw [he]
    exact ⟨rebased (u ()) 1,subset_closure ⟨(),1,rfl⟩⟩
  obtain ⟨Ω,mΩ,μ,hμ,F,S,θ,hθ,mom,reg,word,hc,hz,hj,_⟩ := T.ergodic C D b₀ b₁ r₀ r₁ ne
  exact ⟨Ω,mΩ,μ,hμ,F,S,θ,T.constant,hθ,mom,reg,word,hc,hz,hj⟩

end QINilpotent.PaperI.Hull
