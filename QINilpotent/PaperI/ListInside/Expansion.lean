module

public import QINilpotent.PaperI.ListInside.Formula

/-! A bounded family of smooth tests is represented by a fixed compact
family of Lipschitz kernels. Each variable costs two ordinary derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable {K : Set L} {A B : ℝ} {m : ℕ}
variable {ι : Type*} [FiniteDimensional ℝ L] {P : Parameter} {s : Finset ι}
    {v : Basis ι ℝ L} {E : Set L}

def Expansion (e : ExpChart G L) (v : Basis ι ℝ L) (K E : Set L) (s : Finset ι) : Prop :=
  ∃ (P : Parameter) (f : Factors P L) (m : ℕ), ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : Kernel e, Supported K φ → SmallTest m A φ →
    ∃ w : L → P.T → ℝ, Continuous (Function.uncurry w) ∧ (∀ z t, |w z t| ≤ C) ∧
    ∀ x ∈ E, ∀ z, (∀ j ∈ s, axis v j z = 0) →
      value φ (z + portion v s x) = ∫ t, w z t * f.F t x ∂P.κ

theorem empty_expansion (e : ExpChart G L) (v : Basis ι ℝ L) (K E : Set L) :
    Expansion e v K E ∅ := by
  refine ⟨Parameter.point,Factors.one,0,fun A ha => ⟨A,ha,fun φ _ m => ?_⟩⟩
  refine ⟨fun z _ => value φ z,(value_smooth φ).continuous.comp continuous_fst,
    fun z _ => ?_,fun x _ z _ => ?_⟩
  · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using m 0 le_rfl z
  change _ = ∫ _ : Unit, value φ z * 1 ∂Measure.dirac ()
  simp [portion]

theorem Expansion.step [DecidableEq ι] (h : Expansion e v K E s)
    (hK : IsCompact K) (hE : IsCompact E) {j : ι} (hj : j ∉ s) :
    Expansion e v K E (insert j s) := by
  obtain ⟨P,f,m,d⟩ := h
  obtain ⟨B,hB,k,r⟩ := axis_bound (axis v j) hK hE
  refine ⟨P.more B,f.more (axis v j) hB,m+2,fun A ha => ?_⟩
  obtain ⟨C,hC,a⟩ := d (‖v j‖*(‖v j‖*A)) (by positivity)
  refine ⟨C,hC,fun φ hs hφ => ?_⟩
  obtain ⟨w,ct,b,q⟩ := a _ (partial_support (v j) (partial_support (v j) hs))
    (partial_bound (v j) (partial_bound (v j) hφ))
  refine ⟨fun z t => w (z + t.1.val • v j) t.2,?_,fun z t => b _ _,fun x hx z hz => ?_⟩
  · have c : Continuous (fun p : L × (Icc (-B) B × P.T) =>
        (p.1 + p.2.1.val • v j,p.2.2)) := by fun_prop
    exact ct.comp c
  have out : z + portion v s x + (-B) • v j ∉ K := by
    intro he
    have t := k _ he
    rw [map_add,map_add,hz j (Finset.mem_insert_self _ _),portion_zero hj,
      map_smul,axis_self,smul_eq_mul,mul_one,zero_add,zero_add] at t
    exact (lt_irrefl _ t)
  have eq : z + portion v (insert j s) x = z + portion v s x + axis v j x • v j := by
    simp only [portion,Finset.sum_insert hj]
    abel
  rw [eq,partial_ramp φ _ (v j) (r x hx) hs out,f.integral_more _ _ ct _ (v j) _ (r x hx)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [add_right_comm z, q x hx]
  intro u hu
  rw [map_add,hz u (Finset.mem_insert_of_mem hu),map_smul,
    axis_other (ne_of_mem_of_not_mem hu hj),smul_zero,zero_add]

theorem expansion (e : ExpChart G L) (hK : IsCompact K) (hE : IsCompact E) :
    ∃ (P : Parameter) (f : Factors P L) (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ φ : Kernel e, Supported K φ → SmallTest m 1 φ →
      ∃ w : P.T → ℝ, Continuous w ∧ (∀ t, |w t| ≤ C) ∧
        ∀ x ∈ E, value φ x = ∫ t, w t * f.F t x ∂P.κ := by
  classical
  let v := Module.finBasis ℝ L
  have h (s : Finset (Fin (finrank ℝ L))) : Expansion e v K E s := by
    induction s using Finset.induction_on with
    | empty => exact empty_expansion _ _ _ _
    | insert _ _ he ih => exact ih.step hK hE he
  obtain ⟨P,f,m,d⟩ := h Finset.univ
  obtain ⟨C,hC,c⟩ := d 1 zero_le_one
  refine ⟨P,f,m,C,hC,fun φ hs hφ => ?_⟩
  obtain ⟨w,hw,b,e⟩ := c φ hs hφ
  refine ⟨w 0,hw.comp (continuous_const.prodMk continuous_id),b 0,fun x hx => ?_⟩
  simpa only [portion_all,zero_add] using e x hx 0 (fun _ _ => map_zero _)

end QINilpotent.PaperI.Transfer
