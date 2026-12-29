module

public import QINilpotent.PaperI.SmoothOrbit.Sizes

/-! Uniform simultaneous smoothing follows from the dyadic one-third bound on increments. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}
variable {α : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : S.Strong) (h : Scalar.Closed S e (lower α))

include C hS h in
theorem ThirdGrowth.window (red : Reduced S α) (ht : ThirdGrowth R e α)
    (X : Set L) (hx : X.Finite) : Nonempty (Mark.Window R e α X) := by
  obtain ⟨n,⟨F⟩⟩ := frame C
  obtain ⟨K⟩ := F.kernel C
  obtain ⟨A,B,sq,fr,p,q,ba⟩ := on_samples K ht
  obtain ⟨J,hJ,hj⟩ := K.costs hx
  have eq (j : ℕ) := K.pairing C hS h R (show (8:ℝ)^j ≠ 0 by positivity)
  refine ⟨{
    u := fun j => K.smoothValue R α (8^j)
    d := fun j => graphMap hS C.smooth (eq j)
    graph := fun j => graph hS C.smooth (eq j) R
    centred := ?_
    A := fun j => J * A j
    B := fun j => J * B j
    sq := ?_
    fourth := ?_
    size₂ := fun j => (K.sizes (p j) (q j) (ba j) hJ).1
    size₄ := fun j => (K.sizes (p j) (q j) (ba j) hJ).2
    rem₂ := fun j x h₁ => (K.residual C (p j) (q j) (ba j) x (hj x h₁)).1
    rem₄ := fun j x h₁ => (K.residual C (p j) (q j) (ba j) x (hj x h₁)).2 }⟩
  · intro j
    rw [Frame.Kernel.smoothValue,map_neg]
    exact Submodule.neg_mem _ (weigh_centred K.smooth.continuous K.compact (samples_cont _)
      (fun z => centred R red _))
  · simp only [mul_pow]
    exact sq.mul_left _
  · simp only [mul_pow]
    exact fr.mul_left _

end QINilpotent.PaperI.Window
