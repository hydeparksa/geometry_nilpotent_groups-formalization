module

public import QINilpotent.PaperI.FreePassing.Pair
public import QINilpotent.PaperI.WordComparison.Path
public import QINilpotent.PaperI.WordComparison.Third
public import QINilpotent.PaperI.NetReadings.Theorem
public import QINilpotent.PaperI.CubicLimit.Theorem
public import QINilpotent.PaperI.RelatorGrowth.Theorem
public import QINilpotent.PaperI.InnerScaling.Theorem

/-! On a free model the path estimates give the reading on every cubic
ray. The same choice of second and third maps is used in both statements. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
variable {U B Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup B] [Module ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (X : Split Q) (Y : Split P)
    (r : F.Acts S) {z : Values M (Hilbert μ)} (hz : PolyMoments μ (rep z))
    (h : (r.change X hz.all).Marked a S θ)
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
    (reg : UniformFirst a (ordinary F (X.project 0))) {Φ : T → M} (s : F.Limit Y X Φ)

include h mom hc one reg s

set_option maxHeartbeats 1000000 in
theorem trials :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (R₂ : Piece (second I) (third I) B)
      (hn : Attains I θ),
      let b := h.firstMap Q P I hn
      let E := stable (residual S θ V P b)
      let p := (X.project 0).comp V.s
      let J := Image E p
      ∀ {c : ℕ} (W : Model J c) (h3 : 3 ≤ c) (hm : m ≤ c)
        (ρ : W.G →* A), Continuous ρ → (∀ g, ρ g ∈ b.DOver V P E) →
        (∀ v, Φ (Y.pr 0 (a.exp.symm (ρ (W.H.horizontal.lift v)))) = (v.val : X.Layer 0).val) →
      ∀ π : X.Layer 0 →ₗ[ℝ] J, (∀ v : J, π v.val = v) →
      ∀ q : M →ₗ[ℝ] Z, Eligible V (b.DOver V P E) (fun l => errorSize V l a S θ) E q →
        let q₃ := W.third h3 (induced (tensor V q) E p)
        ∃ ε : ℝ, PathEstimates W.H (X.project 0) J.subtype π (W.pairReading X hm) q₃
            F (r.change X hz.all) ρ (π.comp (p.comp V.p))
            ((projectPair E p (pairing V R₂ q) ((X.project 1).comp R₂.s)).comp (read₂ V R₂)) q ε ∧
          ∀ y ∈ stratum W.e W.i 2, RayReading μ 3
            (fun t ω => q ((r.change X hz.all).b (ρ (W.e.exp (t • y))) ω)) (q₃ y) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I V R₂ hn b E p J c W h3 hm ρ hρ into mark π pr q el q₃
  obtain ⟨K,lip⟩ := reg.original_lip hρ π W.H
  have first (v : J) : π (X.project 0 (Φ (Y.pr 0
      (a.exp.symm (ρ (W.H.horizontal.lift v)))))) = v := by
    rw [mark,show X.project 0 v.val.val = v.val from Subtype.ext (X.fix_layer 0 v.val),pr]
  obtain ⟨ε,path⟩ := le_path (e := W.e) (D := W.D) (c := c) (K := K)
    Q P hρ X q r hz h mom hc one I V R₂ hn into el W.H π pr lip (W.pairReading X hm) q₃
    (W.pair_bracket X hm) (W.third_tensor h3 _)
  exact ⟨ε,path,fun _ hy => cubic_reading W.H Q P hρ Y X π s first lip path hy⟩

end QINilpotent.PaperI.Geometry.Free
