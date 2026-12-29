module

public import QINilpotent.PaperI.CycleShear.Conclusion
public import QINilpotent.Common.FiniteSeries

/-! Finite words on rays, with one real parameter shared by all letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

noncomputable def ray (e : ExpChart G L) (x : L) : ℝ → G := fun r => e.exp (r • x)

inductive Word (e : ExpChart G L) : (ℝ → G) → Prop
  | one : Word e 1
  | cons (x : L) {p : ℝ → G} : Word e p → Word e (ray e x * p)

omit [IsTopologicalGroup G] in
theorem letter (x : L) : Word e (ray e x) := by simpa using Word.cons x (Word.one (e := e))

omit [IsTopologicalGroup G] in
theorem Word.mul {p q : ℝ → G} (hp : Word e p) (hq : Word e q) : Word e (p*q) := by
  induction hp with
  | one => rwa [one_mul]
  | cons x _ ih => rw [mul_assoc]; exact .cons x ih

omit [IsTopologicalGroup G] in
theorem Word.inv {p : ℝ → G} (hp : Word e p) : Word e p⁻¹ := by
  induction hp with
  | one => rw [inv_one]; exact .one
  | cons x _ ih =>
    rw [mul_inv_rev,show (ray e x)⁻¹ = ray e (-x) from funext fun r => by
      simp only [Pi.inv_apply,ray,smul_neg,e.neg]]
    exact ih.mul (letter _)

def Axis (e : ExpChart G L) (v : ℝ → L) :=
  ∃ (p : ℝ → G) (x : L), Word e p ∧ ∀ r, v r = e.Ad (p r) (r • x)

theorem Axis.base (x : L) : Axis e (fun r : ℝ => r • x) :=
  ⟨1,x,.one,fun _ => (e.Ad_one _).symm⟩

theorem Axis.word {v : ℝ → L} (hv : Axis e v) (s : ℝ) :
    Word e (fun r => e.exp (s • v r)) := by
  obtain ⟨p,x,hp,he⟩ := hv
  have hh : (fun r => e.exp (s • v r)) = p * ray e (s • x) * p⁻¹ := by
    funext r
    simp only [he,← map_smul,e.exp_Ad,Pi.mul_apply,ray,Pi.inv_apply,smul_comm s r]
  rw [hh]
  exact (hp.mul (letter _)).mul hp.inv

theorem Axis.rotate {v : ℝ → L} (hv : Axis e v) {p : ℝ → G} (hp : Word e p) :
    Axis e (fun r => e.Ad (p r) (v r)) := by
  obtain ⟨q,x,hq,he⟩ := hv
  exact ⟨p*q,x,hp.mul hq,fun r => by simp only [he,Pi.mul_apply,e.Ad_mul]⟩

end QINilpotent.PaperI.Window
