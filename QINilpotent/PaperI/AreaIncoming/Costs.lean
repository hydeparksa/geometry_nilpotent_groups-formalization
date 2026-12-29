module

public import QINilpotent.PaperI.AreaIncoming.Cubic
public import QINilpotent.PaperI.AreaBounds.CostOn

/-! Putting the costs of fresh subintervals and incoming values on the same dyadic scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X Y : Type*} {B : Set X} {D : Set Y} {u v d : ℝ} {f g : ℕ → X → Hilbert μ}

theorem CostOn.product (h : CostOn B u f) (j : CostOn B v g) :
    CostOn B (u+v) (fun n x => product (f n x) (g n x)) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨J,hJ,c⟩ := j
  refine ⟨_,holder hK hJ,fun n x hx =>
    ((b n x hx).product (c n x hx)).mono fun _ => le_of_eq ?_⟩
  rw [Real.rpow_add (by positivity)]
  ring

theorem CostOn.fixed {x : Hilbert μ} (h : PolyMoments μ x) (B : Set X) :
    CostOn B 0 (fun _ _ => x) := by
  refine ⟨_,h.allowance,fun n t _ => ?_⟩
  simpa only [Real.rpow_zero,mul_one] using Bound.of_poly h

theorem CostOn.incoming (h : CostOn B u f) :
    CostOn (B ×ˢ Icc (0:ℝ) 1) u (fun n z => f n z.1) :=
  h.comp (i := fun _ => Prod.fst) fun _ _ hz => hz.1

theorem ArmCost.scale {a : ℝ} {A : ℝ → Hilbert μ} (h : ArmCost u A) (ha : 0 ≤ a)
    (B : Set X) :
    CostOn (B ×ˢ Icc (0:ℝ) 1) (a*u) (fun n z => A ((2^n:ℝ)^a*z.2)) := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨K,hK,fun n z hz => ?_⟩
  have ht := hz.2
  have hp := Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) ha
  have hn : 0 ≤ (2^n:ℝ)^a := by positivity
  rw [Real.rpow_mul (by positivity)]
  exact b _ hp _ ⟨mul_nonneg hn ht.1,mul_le_of_le_one_right hn ht.2⟩

theorem ArmCost.fresh {a : ℝ} {A : ℝ → Hilbert μ} {G : Type*} [Group G]
    {S : Action G (Hilbert μ)} (h : ArmCost u A) (ha : 0 ≤ a)
    (P : Spatial S) (B : Set X) (i : ℕ → X → G) :
    CostOn (B ×ˢ Icc (0:ℝ) 1) (a*u)
      (fun n z => S.T (i n z.1) (A ((2^n:ℝ)^a*z.2))) :=
  (h.scale ha B).shift P (fun n z => i n z.1)

end QINilpotent.PaperI.Areas
