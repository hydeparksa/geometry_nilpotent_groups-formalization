module

public import QINilpotent.PaperI.BoxPolynomial.Regular

/-! Vanishing of the weak derivatives and the growth estimate imply scalar linearity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ]
variable {ρ K : ℝ} {n : ℕ}

theorem killed_linear (g : C(G, ℝ)) (hp : 0 < ρ)
    (bound : ∀ (j : ℕ) {y : G}, dist 1 y ≤ ρ*8^j → ‖g y‖ ≤ K*32^j)
    (base : g 1 = 0)
    (kill : killed (horizontal (stratifiedLaw H) univ i) n (regular μ e univ g)) :
    ∃ a : V →ₗ[ℝ] ℝ, ∀ y, g y = a (H.horizontal.p y) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have : ConnectedSpace G := e.exp.connectedSpace_iff.mp inferInstance
  have := haar_log e D μ H.smooth
  obtain ⟨p,hp',eq⟩ := polynomial_horizontal H (μ.map e.exp.symm) isOpen_univ
    isConnected_univ kill
  exact radial_rigidity H hp bound base hp' (representative H μ eq)

end QINilpotent.PaperI.Geometry
