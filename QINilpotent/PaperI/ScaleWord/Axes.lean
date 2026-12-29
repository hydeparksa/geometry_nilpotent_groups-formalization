module

public import QINilpotent.PaperI.ScaleWord.Expressions

/-! An axis at scale zero lifts to a word centred at all scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

def Centred (f : ℝ × L → L) := ∀ t, f (t,0) = 0

variable {P} {x : L}

theorem Axis.word (hx : P.Axis x) (a : L →ₗ[ℝ] ℝ) :
    ∃ f, P.Word f ∧ Centred f ∧ ∀ z, f (0,z) = a z • x := by
  induction hx with
  | first x => exact ⟨_,Word.ray x (.linear a),fun _ => by simp,fun _ => rfl⟩
  | move x _ ih =>
    obtain ⟨f,hf,zf,eq⟩ := ih
    refine ⟨_,P.word_move x hf,fun t => ?_,fun z => ?_⟩
    · dsimp only
      rw [zf,P.prod_right,P.prod_inv_right]
    · dsimp only
      rw [eq,← map_smul]
      apply P.chart.exp.injective
      rw [P.chart.exp_Ad,← P.chart.neg,P.chart_mul,P.chart_mul]

def Tangent (f : ℝ × L → L) (A : L → L) :=
  ∀ v, HasDerivAt (fun s : ℝ => f (0,s • v)) (A v) 0

theorem Axis.tangent (hx : P.Axis x) (a : L →ₗ[ℝ] ℝ) :
    ∃ f, P.Word f ∧ Centred f ∧ Tangent f (fun v => a v • x) := by
  obtain ⟨f,h,z,m⟩ := hx.word a
  refine ⟨f,h,z,fun v => ?_⟩
  simp only [m,map_smul,smul_assoc]
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (a v • x)

theorem Tangent.join {f g : ℝ × L → L} {A B : L → L} (P : Split C)
    (df : Tangent f A) (dg : Tangent g B) (hf : Centred f) (hg : Centred g) :
    Tangent (fun p => P.prod p.1 (f p) (g p)) (fun v => A v + B v) := by
  intro v
  have der := (df v).prodMk (dg v)
  have he : HasFDerivAt P.chart.product (fderiv ℝ P.chart.product 0)
      (f (0,(0 : ℝ) • v), g (0,(0 : ℝ) • v)) := by
    rw [zero_smul,hf,hg]
    exact P.chart.smooth.hasFDerivAt
  exact (he.comp_hasDerivAt 0 der).congr_deriv (P.chart.product_derivative _ _)

end Split

end QINilpotent.PaperI.Scaling
