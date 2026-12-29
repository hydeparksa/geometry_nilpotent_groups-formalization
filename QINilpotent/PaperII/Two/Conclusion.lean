module

public import QINilpotent.PaperII.Two.Bounds

/-! Paper II §5, red:two. With these tests the energy estimate holds
with zero exceptional subspace in the basis of the two axes. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff

open Forms Variation Adapted Homology Retract
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : V} {s t : ℝ} {ι : Type} [Fintype ι] {b : Basis ι ℝ L}
    {w : ι → Parity.Degree} {P : Multiset Parity.Degree}
    {p : Parity.Degree} {z : Chain L (n+1)} {α : Form L (n+1)}
    {τ u : V ≃ₗ[ℝ] V} {J U : L →L[ℝ] L}
open Cartan
variable {P₁ : (L →L[ℝ] L) → ℝ} {η : ℝ}
    {F Q : (L →L[ℝ] L) → ℝ}
    {r : Exponents} {δ M : ℝ} {v : Basis (Fin 2) ℝ V}

open Filter MeasureTheory Measure

theorem has_tests (h : Plane H x y) (f : H.tensor.first = ⊥)
    (mono : ∀ a ∈ fullGroup H.horizontal, Monomial a x y) (hx : v 0 = x) (hy : v 1 = y) :
    HasTests H v ⊥ (fullGroup H.horizontal) := by
  obtain ⟨r,η,F,Q,d⟩ := data h f
  apply Eventually.of_forall
  intro m
  obtain ⟨M,p,l⟩ := bounds h.left (Character.right h) m
  refine ⟨_,d.test M⁻¹ M,d.zero v M⁻¹ M,1,one_pos,?_⟩
  intro a ma u A k g
  obtain ⟨s,t,c⟩ := mono a ma
  obtain ⟨⟨hs,au⟩,⟨ht,bt⟩⟩ := l u c
  rw [one_mul]
  exact (two_distance v hx hy c).trans_le (d.bound k g (inv_pos.mpr p) hs ht au bt c)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include μ

theorem red_two (h : Plane H x y) (f : H.tensor.first = ⊥)
    (mono : ∀ a ∈ fullGroup H.horizontal, Monomial a x y) : globalAffinity D := by
  obtain ⟨v,hx,hy⟩ := Character.frame h
  exact Decay.red_energy H μ v ⊥ f no_rank (has_tests h f mono hx hy)

end QINilpotent.PaperII.Two
