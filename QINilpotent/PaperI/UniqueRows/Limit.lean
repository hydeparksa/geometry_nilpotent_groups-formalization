module

public import QINilpotent.PaperI.UniqueRows.Decompose

/-! The projected second correction has a common limit on every regular row of the alternating form. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise
open OneThird

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ χ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ} (D : Diagonal V f n)
    (st : Spatial S) (strong : S.Strong)
    (reg : ∀ i a v, D.x i (V.act (avg ψ) a v) = 0)
    (win : ∀ i, Windows e S ((eta V.p ψ).flip (D.x i)))
    (l : Dual ℝ W) (kill : ∀ a, (∀ i, D.x i a = 0) → ∀ b, l (beta V T a b) = 0)
include st strong reg win

theorem regular_pair (i k : Fin n) (a : L) :
    Tendsto (fun j => ⟪h.prim hS law hn V hP j (D.x i),cut (P j) (eta V.p ψ a) (D.x k)⟫)
      atTop (𝓝 (Threshold.limit e S a (eta V.p ψ a (D.x i)) (eta V.p ψ a (D.x k)))) := by
  have he (j : ℕ) :
      ⟪h.prim hS law hn V hP j (D.x i),cut (P j) (eta V.p ψ a) (D.x k)⟫ =
        ⟪h.prim hS law hn V hP j (D.x i),eta V.p ψ a (D.x k)⟫ := by
    rw [cut_apply,← (P j).symm,(P j).eq (h.solves hS law hn V hP j (D.x i)).1]
  simp_rw [he]
  exact limit_of_powers strong (by norm_num) (by norm_num) (by norm_num)
    (power st strong (win i) a) (power st strong (win k) a)
    hP (eta_centred hS V.p a (D.x k)) (fun j => D.primitive hS law h hn hP reg i j a)

include kill in
omit [FiniteDimensional ℝ W] in
theorem regular_limit (a : L) :
    Tendsto (fun j => l (h.correction hS law hn V T hP j a))
      atTop (𝓝 ((1/2:ℝ) * ∑ i, ∑ k,
        Threshold.limit e S a (eta V.p ψ a (D.x i)) (eta V.p ψ a (D.x k)) *
          l (beta V T (D.u i) (D.u k)))) := by
  simp only [MC.correction,K_apply,map_smul,smul_eq_mul,expand_pair D _ l (beta_skew V T) kill]
  exact (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun k _ =>
    (regular_pair hS law h hn V hP D st strong reg win i k a).mul_const _))).const_mul _

end QINilpotent.PaperI.Ambiguity
