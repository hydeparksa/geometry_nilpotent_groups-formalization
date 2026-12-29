module

public import QINilpotent.PaperI.SmoothWord.Transfer

/-! All sample points over a compact parameter set lie in a fixed multiple of the word ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

open scoped Pointwise

variable {n : ℕ} {S : Set (Params n)}

def Short (S : Set (Params n)) (p : Params n → ℝ → G) :=
  ∃ (B : Set G) (d : ℕ), IsCompact B ∧ ∀ z ∈ S, ∀ k : ℕ, p z k ∈ B ^ (d*k)

omit [IsTopologicalGroup G] in
theorem Short.one : Short S (1 : Params n → ℝ → G) :=
  ⟨∅,0,isCompact_empty,fun z _ k => by rw [zero_mul,pow_zero]; exact Set.one_mem_one⟩

omit [IsTopologicalGroup G] in
theorem Short.mul {p q : Params n → ℝ → G} (hp : Short S p) (hq : Short S q) :
    Short S (p*q) := by
  obtain ⟨A,a,hA,pa⟩ := hp
  obtain ⟨B,b,hB,pb⟩ := hq
  refine ⟨A ∪ B,a+b,hA.union hB,fun z hz k => ?_⟩
  rw [add_mul,pow_add]
  exact Set.mul_mem_mul (Set.pow_subset_pow_left subset_union_left (pa z hz k))
    (Set.pow_subset_pow_left subset_union_right (pb z hz k))

omit [IsTopologicalGroup G] in
theorem Short.letter (e : ExpChart G L) (hs : IsCompact S) {x : Params n → L} (hx : Continuous x) :
    Short S (fun z => ray e (x z)) := by
  refine ⟨(e.exp ∘ x) '' S,1,hs.image (e.exp.continuous.comp hx),fun z hz k => ?_⟩
  rw [one_mul]
  change e.exp ((k : ℝ) • x z) ∈ _
  rw [← e.nat_pow]
  exact Set.pow_mem_pow (mem_image_of_mem _ hz)

omit [IsTopologicalGroup G] in
theorem Word.short {p : ℝ → G} (hp : Word e p) (hs : IsCompact S) :
    Short S (fun _ => p) := by
  induction hp with
  | one => exact .one
  | cons x _ ih => exact (Short.letter e hs (continuous_const (y := x))).mul ih

theorem Axis.short {v : ℝ → L} (hv : Axis e v) (hs : IsCompact S) (i : Fin n) :
    Short S (fun z r => e.exp (z i • v r)) := by
  obtain ⟨p,x,hp,he⟩ := hv
  have hh : (fun (z : Params n) r => e.exp (z i • v r)) =
      (fun z => p * ray e (z i • x) * p⁻¹) := by
    funext z r
    simp only [he,← map_smul,e.exp_Ad,Pi.mul_apply,ray,Pi.inv_apply,smul_comm (z i) r]
  rw [hh]
  exact ((hp.short hs).mul (Short.letter e hs ((continuous_apply i).smul
    (continuous_const (y := x))))).mul (hp.inv.short hs)

theorem Frame.short (F : Frame e n) (hs : IsCompact S) : Short S F.sample := by
  unfold Frame.sample
  generalize List.finRange n = l
  induction l with
  | nil => exact .one
  | cons i l ih => exact ((F.ax i).short hs i).mul ih

end QINilpotent.PaperI.Window
