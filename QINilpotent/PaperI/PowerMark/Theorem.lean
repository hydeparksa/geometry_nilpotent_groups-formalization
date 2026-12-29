module

public import QINilpotent.PaperI.PowerMark.System

/-! An arbitrary spanning list of inner directions with any compatible reference lifts realises the ordered system of §9. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable {A : Type*} [Group A] [MetricSpace A] {F : Cocycle μ G d}
    {N : Submodule ℝ M}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) (h : F.Marked e S θ)

variable [IsTopologicalGroup A] {W P ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {a : ExpChart A W} {i : P →ₗ[ℝ] W} {δ : Dilations A} {k : ℕ}
    (J : Stratified a δ i k) (v : Basis ι ℝ P) {U : Type*} [AddCommGroup U] [Module ℝ U]
    {r : A →* G} {s : A →* H} {X : ι → L} {Y : ι → M}
    (phys : ∀ j, ∀ t : ℝ, r (a.exp (t • i (v j))) = e.exp (t • X j))
    (mark : ∀ j, ∀ t : ℝ, s (a.exp (t • i (v j))) = d.exp (t • Y j))
variable (mom : ∀ t, PolyMoments μ (rep (θ t))) (hr : Continuous r) (hs : Continuous s)

include Q C h J phys mark mom hr hs in
theorem system [FiniteDimensional ℝ U] :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_span : FirstMap.inner (avg θ) I ≤ Submodule.span ℝ (range X))
      (_hy : ∀ j, Y j ∈ I) (_agree : ∀ j, V.p (Y j) = V.p (avg θ (X j))),
    Nonempty (System (action S r) a (fun j => i (v j))
      (fun j => V.p (avg θ (X j))) (tensor V p)
      (fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill hx span hy agree
  have b := h.firstMap D C I hn
  have hN : d.ideal I.toSubmodule := fun _ _ ht => I.lie_mem ht
  have hc := (Cocycle.concentrated_iff D I).mpr hn
  have inner (g : A) : mean μ (θ (e.exp.symm (r g))) ∈ I.toSubmodule :=
    hom_in J v phys (b.exp_mem C) hx g
  have image (g : A) : d.exp.symm (s g) ∈ I.toSubmodule :=
    hom_in J v mark (D.exp_mem hN.closedUnder) hy g
  have onto := covers v C phys (b.exp_mem C) span
  have he := reference (D := D) C J v phys mark I V _ b hx hy agree
  let L₀ := onList Q C h hN hc hr inner hs image
  let R := potential Q I V p kill L₀
  let B := fun j => coefficients V p (Y j) (rep (θ (X j)))
  have eq (j : ι) : Equations R a (i (v j)) (B j) :=
    equations Q I V p kill L₀
      (Powers.direction Q C h hN hc hr inner hs image mom (hx j) (hy j) (phys j) (mark j))
  refine ⟨⟨R,B,eq,agree,?_,?_⟩⟩
  · intro l
    funext g
    apply Lp.ext
    exact (R.row_ae l g).trans (physical_value (D := D) h I V hn l (r g)
      (inner g) (d.exp.symm (s g)) (he g)).symm
  intro j l
  exact velocity_centred (D := D) C h I V hn b onto _ (hx j) _ (agree j) l _
    ((eq j).speed_ae l)

end QINilpotent.PaperI.Powers
