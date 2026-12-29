module

public import QINilpotent.PaperI.SmoothWord.Length

/-! A weak orbit derivative, tested against smooth vectors of the second moment action. -/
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

def Pairing (S : Action G (Hilbert μ)) (e : ExpChart G L) (a : L) (u v : Fourth μ) :=
  ∀ y, S.Smooth e y → ⟪embed v,y⟫ = -⟪embed u,S.D e a y⟫

omit [IsTopologicalGroup G] in
theorem Pairing.line (law : smoothLaw e) (h : Pairing S e a u v)
    {y : Hilbert μ} (hy : S.Smooth e y) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪S.T (e.exp (s • a)) (embed u),y⟫)
      ⟪S.T (e.exp (t • a)) (embed v),y⟫ t := by
  let g := e.exp (t • a)
  have ht := hy.shift law g⁻¹
  have hh := (hasDerivAt_const (0:ℝ) (embed u)).inner ℝ (ht.inverse law a)
  simp only [inner_zero_left,add_zero,inner_neg_right,← h _ ht] at hh
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simp only [zero_add,zero_smul,e.zero,inv_one,S.one,S.adj,inv_inv] at hh
  simpa only [g,e.line,S.mul] using hh

end QINilpotent.PaperI.Window
