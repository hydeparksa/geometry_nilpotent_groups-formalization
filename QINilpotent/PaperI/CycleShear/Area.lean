module

public import QINilpotent.PaperI.CycleShear.Closed

/-! The quadratic Maurer–Cartan defect agrees with the exterior product in the second moment space. -/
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
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {V : Piece N (second N) U} (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ}
namespace Diagonal
variable (D : Diagonal V f n)
variable (hc : Central N) (reg : ∀ i a v, D.x i (V.act (avg ψ) a v) = 0)
variable (i : Fin n) (α B : L →ₗ[ℝ] Fourth μ)
    (ha : ∀ a, embed (α a) = D.alpha (ψ := ψ) i a)
    (hb : ∀ a, embed (B a) = D.passive (ψ := ψ) i a)
    (strong : S.Strong) (R : FourthAction S)

include hn ha hb
omit [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem area_eq : D.area hS law h i = Chain.wedge α B := by
  funext a b
  apply Lp.ext
  have he (v : L) : α v =ᵐ[μ] D.alpha (ψ := ψ) i v :=
    (embed_ae (α v)).symm.trans (ha v ▸ Filter.EventuallyEq.rfl)
  have hk (v : L) : B v =ᵐ[μ] D.passive (ψ := ψ) i v :=
    (embed_ae (B v)).symm.trans (hb v ▸ Filter.EventuallyEq.rfl)
  filter_upwards [D.area_real hS law h hn i a b,he a,he b,hk a,hk b,
    times_ae (α a) (B b),times_ae (α b) (B a),
    Lp.coeFn_sub (times (α a) (B b)) (times (α b) (B a))] with x hw a₁ a₂ b₁ b₂ h₁ h₂ hs
  rw [Chain.wedge,hs,Pi.sub_apply,h₁,h₂,a₁,a₂,b₁,b₂,hw]
  rfl

include hc reg strong in
theorem cycle_limit (z : Chains L) (hz : boundary e z = 0)
    (W : Window R e α (directions (Chain.indices z) Chain.direction
      (Chain.Y z (D.shear (avg ψ) i)))) :
    Tendsto (fun j => ⟪h.prim hS law hn V hP j (D.x i),read (D.area hS law h i) z⟫)
      atTop (𝓝 0) := by
  rw [D.area_eq hS law h hn i α B ha hb]
  apply Chain.cycle z (D.shear (avg ψ) i) B α strong law hz _ W hP
  · intro j v
    rw [ha]
    exact D.primitive hS law h hn hP reg i j v
  · intro a b u hu
    simp only [hb,ha]
    exact D.curl hS law h hn hc reg i a b u hu

end Diagonal

end QINilpotent.PaperI.Mark
