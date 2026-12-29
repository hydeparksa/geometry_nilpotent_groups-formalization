module

public import QINilpotent.PaperII.Swept.Covering

/-! Sweeping along the parallel lines. The extra real parameter
can be translated before the estimate, since the base coordinate
then changes only by a right translation. -/
@[expose] public section
namespace QINilpotent.PaperII.Swept
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S : Set G}
    {v : V} {x y : G} {r s t : ℝ} {k l C : ℝ≥0}

def sweep (P : Horizontal e D V) (v : V) (F : G → G) (f : G → ℝ) (p : G × ℝ) :=
  (path P (F p.1) v p.2,f p.1)

def tube (P : Horizontal e D V) (v : V) (F : G → G) (f : G → ℝ) (S : Set G) :=
  sweep P v F f '' (S ×ˢ univ)

omit [IsTopologicalGroup G] in
theorem line_add (P : Horizontal e D V) (x : G) (v : V) (s t : ℝ) :
    path P (path P x v s) v t = path P x v (s+t) := by
  simp only [path,Horizontal.lift,map_smul,mul_assoc,e.line]

omit [IsTopologicalGroup G] in
theorem line_zero (P : Horizontal e D V) (x : G) (v : V) : path P x v 0 = x := by
  simp [path,Horizontal.lift,e.zero]

omit [IsTopologicalGroup G] in
theorem mem_tube : (y,t) ∈ tube P v F f S ↔
    ∃ x ∈ S, ∃ s : ℝ, F x = path P y v s ∧ f x = t := by
  constructor
  · rintro ⟨⟨x,s⟩,m,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨x,m.1,-s,by rw [line_add,add_neg_cancel,line_zero],rfl⟩
  rintro ⟨x,m,s,p,q⟩
  exact ⟨(x,-s),⟨m,mem_univ _⟩,by simp only [sweep,p,q,line_add,add_neg_cancel,line_zero]⟩

omit [IsTopologicalGroup G] in
theorem near [IsIsometricSMul G G] (a : LipschitzWith C (path P 1 v)) (u : LipschitzOnWith k F S)
    (m : x ∈ S) (n : y ∈ S) (hx : dist y x < r) (ht : dist t s < r) :
    dist (path P (F y) v t * P.lift ((-s) • v)) (F x) < (C+k+1 : ℝ) * r := by
  change dist (path P (path P (F y) v t) v (-s)) _ < _
  rw [line_add,← sub_eq_add_neg]
  have z : dist (path P (F y) v (t-s)) (F y) ≤ C * dist t s := by
    have d := a.dist_le_mul (t-s) 0
    rw [line_zero,Real.dist_eq,sub_zero,← Real.dist_eq] at d
    unfold path at d ⊢
    rw [one_mul] at d
    simpa only [dist_mul_left,mul_one] using!
      (show dist (F y * P.lift ((t-s) • v)) (F y * 1) ≤ C * dist t s by
        rw [dist_mul_left]; exact d)
  have := dist_nonneg.trans_lt ht
  exact (dist_triangle _ (F y) _).trans_lt (by
    linarith [u.dist_le_mul y n x m,mul_le_mul_of_nonneg_left ht.le C.coe_nonneg,
      mul_le_mul_of_nonneg_left hx.le k.coe_nonneg])

end QINilpotent.PaperII.Swept
