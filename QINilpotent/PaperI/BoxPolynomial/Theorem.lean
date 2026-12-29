module

public import QINilpotent.PaperI.BoxPolynomial.Vector

/-! Paper I §8, the limiting linear map. It suffices to obtain continuous relative coordinates satisfying the two line equations. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}
variable [Fintype ι]
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n}
variable [IsIsometricSMul G G]
variable {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    (q : Box f U Q) (gap : Gap f d) (hs : σ ≤ d) (hk : κ ≤ 1/5) {u : G → V}

variable {w : G → V →ₗ[ℝ] Z} {a : G → Z} {B : V ≃ₗ[ℝ] V}
include hl q gap hs hk

theorem Record.Limits.linear (h : Record.Limits z l u) (b : BlockIso f B)
    (hw : ∀ v, Continuous (fun x => w x v)) (ha : Continuous a)
    (sys : HorizontalSystem (targetFrame H.horizontal B) f.leading u w a) :
    ∃ A : V →ₗ[ℝ] V, ∀ y, u y = A (H.horizontal.p y) := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let μ : Measure G := haar
  have := haar_right e D μ H.smooth
  have he := hs.trans gap.half
  have he' : σ ≤ 1 := by linarith
  have hu := h.continuous hl q he' hk
  obtain ⟨n,k⟩ := variation_killed (stratifiedLaw H) μ hu hw ha H.triangular b
    h.projected (fun x _ hx => h.half hl he x hx) sys
  obtain ⟨ρ,K,hρ,_,bd⟩ := h.growth hl q he'
  exact vector_linear H μ hu hρ bd h.one k

end QINilpotent.PaperI.Geometry
