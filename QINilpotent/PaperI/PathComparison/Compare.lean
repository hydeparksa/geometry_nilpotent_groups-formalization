module

public import QINilpotent.PaperI.PathComparison.Match

/-! Comparison of tensors and of fields with close defects. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {x y : I → Ω → E} {z : I → Ω → F}
variable {ε : ℝ} {w : I → Ω → F} {D : Bisection μ I}

theorem Match.apply [FiniteDimensional ℝ E] {A B : I → Ω → E →ₗ[ℝ] F}
    (h : Match μ r a ε A B) (k : Match μ r b ε x y) :
    Match μ r (a+b) ε (fun i ω => A i ω (x i ω)) (fun i ω => B i ω (y i ω)) := by
  rw [add_comm]
  exact k.bilinear h (LinearMap.id.flip)

theorem Match.triple [FiniteDimensional ℝ E] {u v u' v' : I → Ω → E}
    (h : Match μ r 1 ε x y) (k : Match μ r 1 ε u v) (j : Match μ r 1 ε u' v')
    (t : Triple E F) : Match μ r 3 ε
    (fun i ω => t.T (x i ω) (u i ω) (u' i ω)) (fun i ω => t.T (y i ω) (v i ω) (v' i ω)) := by
  simpa only [show (1:ℝ) + 1 + 1 = 3 by norm_num] using (h.bilinear k t.T).apply j

theorem Bisection.compare (D : Bisection μ I) (ha : 1 < a) (l : LocalGrowth μ D.size x)
    (k : LocalGrowth μ D.size y)
    (h : Growth μ D.size a (fun i ω => D.defect x i ω - D.defect y i ω)) :
    Growth μ D.size a (fun i ω => x i ω - y i ω) := by
  apply D.sew ha (l.sub k)
  apply h.congr
  exact fun _ => Eventually.of_forall fun _ => by simp only [defect,before,after]; abel

theorem Growth.reverse (h : Growth μ r a (fun i ω => x i ω - y i ω)) :
    Growth μ r a (fun i ω => y i ω - x i ω) := by
  simpa only [neg_one_smul,neg_sub] using h.scale (-1)

end QINilpotent.PaperI.Detection
