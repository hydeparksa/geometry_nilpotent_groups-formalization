module

public import QINilpotent.PaperI.UpperReturn.Theorem

/-! The comparison on the free group preserves every price. Restriction to one letter recovers the excluded physical primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} (C : CentralFiltration e c)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Geometry.Free.Model V k) (v : Basis (Axis ι κ Λ) ℝ V)
    (X : Axis ι κ Λ → L) (lc : c ≤ k) {N : Submodule ℝ L} {b : L →ₗ[ℝ] U}
    {P : Plan A τ κ Λ}

omit [Fintype ι] [DecidableEq ι] in
theorem free_infima (f : Dual ℝ U → G → Hilbert μ) :
    infima W.e (fun j => W.i (v j))
      (fun l g => f l (W.hom C lc (v.constr ℝ X) g)) =
    price e X (fun l g p => size p (f l g)) := by
  funext l j
  unfold infima price
  congr 1
  funext s
  exact propext (power_on_letter C W v X lc (w := fun g p => size p (f l g)) j)

theorem free_excluded
    (rad : Traces.radical T = T.first) (ex : NoPrimitive e S N b T A.d f)
    (hx : ∀ j, X j ∈ N) (mx : ∀ j, b (X j) = P.mark j) :
    Excluded A (action S (W.hom C lc (v.constr ℝ X)))
      (fun l g => f l (W.hom C lc (v.constr ℝ X) g)) := by
  rintro i ⟨x,hx',eq⟩
  let j : Axis ι κ Λ := .space none
  have reg : A.x i ∈ (Traces.radical T).dualAnnihilator := rad.symm ▸ A.x_annihilates i
  have hz : A.x i = 0 := by
    refine ex (X j) (hx j) (mx j) _ reg ⟨x,hx',fun t => ?_⟩
    have H := eq (W.e.exp (t • W.i (v j)))
    change f (A.x i) (W.hom C lc (v.constr ℝ X) _) =
      S.T (W.hom C lc (v.constr ℝ X) _) x - x at H
    rwa [W.letter C lc v X] at H
  have y := A.xe i i
  simp [hz] at y

end QINilpotent.PaperI.Upper
