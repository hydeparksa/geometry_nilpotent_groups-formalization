module

public import QINilpotent.PaperI.ListInside.Block

/-! Removing the mass of each Lipschitz kernel by a fixed rank-one
correction preserves the representation on tests of mass zero. -/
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
variable [FiniteDimensional ℝ L] {P : Parameter} {R N M : ℝ} {k f : C_c(G, ℝ)}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    {F : P.T → C_c(G, ℝ)} {w : P.T → ℝ}

noncomputable def centre (ν : Measure G) (k f : C_c(G, ℝ)) :=
  f - (∫ g, f g ∂ν) • k

omit [Group G] [BorelSpace G] in
theorem centre_val (ν : Measure G) (k f : C_c(G, ℝ)) (g : G) :
    centre ν k f g = f g - (∫ y, f y ∂ν) * k g := rfl

omit [Group G] in
theorem centre_mass (hm : ∫ g, k g ∂ν = 1) (f : C_c(G, ℝ)) :
    ∫ g, centre ν k f g ∂ν = 0 := by
  simp only [centre_val,integral_sub (weight_int ν f) ((weight_int ν k).const_mul _),
    integral_const_mul,hm,mul_one,sub_self]

theorem Block.mass_cont (b : Block P e R N F) (ν : Measure G) [IsFiniteMeasureOnCompacts ν] :
    Continuous (fun t => ∫ g, F t g ∂ν) := by
  simpa only [smul_eq_mul,mul_one] using b.continuous ν (continuous_const (y := (1 : ℝ)))

theorem Block.centred (b : Block P e R N F) (hk : Regular e 1 M k)
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] :
    ∃ B A, Block P e B A (fun t => centre ν k (F t)) := by
  obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn (b.mass_cont ν).continuousOn
  refine ⟨max R 1,N + C*M,fun t => ?_,?_⟩
  · have le : |∫ g, F t g ∂ν| ≤ C := c t (mem_univ t)
    exact ((b.regular _).mono (le_max_left _ _) le_rfl).minus
      ((hk.scale _).mono (le_max_right _ _) (mul_le_mul_of_nonneg_right le hk.nonneg))
  exact b.cont.sub (((b.mass_cont ν).comp continuous_fst).mul (k.continuous.comp continuous_snd))

theorem Block.fix (b : Block P e R N F) (hw : Continuous w)
    (eq : ∀ g, φ.val g = ∫ t, w t * F t g ∂P.κ) (hm : ∫ g, weight φ g ∂ν = 0)
    (k : C_c(G, ℝ)) :
    ∀ g, φ.val g = ∫ t, w t * centre ν k (F t) g ∂P.κ := by
  have t := b.exchange ν (continuous_const (y := (1 : ℝ))) hw eq
  simp only [smul_eq_mul,mul_one] at t
  have z : ∫ t, w t * (∫ g, F t g ∂ν) ∂P.κ = 0 := t.symm.trans hm
  intro g
  have a : Continuous (fun t => F t g) := b.cont.comp (continuous_id.prodMk continuous_const)
  have i := (hw.mul a).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := P.κ)
  have j := ((hw.mul (b.mass_cont ν)).mul (continuous_const (y := k g))).integrable_of_hasCompactSupport
    (.of_compactSpace _) (μ := P.κ)
  change Integrable (fun t => w t * F t g) P.κ at i
  change Integrable (fun t => (w t * ∫ g, F t g ∂ν) * k g) P.κ at j
  simp only [centre_val,mul_sub,← mul_assoc,integral_sub i j,integral_mul_const,z,zero_mul,sub_zero]
  exact eq g

variable [IsTopologicalGroup G] [MeasurableSpace L] [BorelSpace L]

omit [IsFiniteMeasureOnCompacts ν] in
theorem centred_expansion [IsHaarMeasure ν] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (hK : IsCompact K) :
    ∃ (P : Parameter) (F : P.T → C_c(G, ℝ)) (R N : ℝ) (m : ℕ) (C : ℝ),
      Block P e R N F ∧ (∀ t, ∫ g, F t g ∂ν = 0) ∧ 0 ≤ C ∧
        ∀ φ : Kernel e, Supported K φ → Cancels (ν.map e.exp.symm) 1 φ → SmallTest m 1 φ →
        ∃ w : P.T → ℝ, Continuous w ∧ (∀ t, |w t| ≤ C) ∧
          ∀ g, φ.val g = ∫ t, w t * F t g ∂P.κ := by
  obtain ⟨P,F,R,N,m,C,b,hC,h⟩ := block_expansion e hK
  obtain ⟨k,bk⟩ := exists_bubble e ν
  obtain ⟨M,hk⟩ := bk.regular
  obtain ⟨R',N',a⟩ := b.centred hk ν
  refine ⟨P,_,R',N',m,C,a,fun _ => centre_mass bk.unit _,hC,fun φ hs c hj => ?_⟩
  obtain ⟨w,ct,f,q⟩ := h φ hs hj
  exact ⟨w,ct,f,b.fix ct q (weight_cancel hν c) k⟩

end QINilpotent.PaperI.Transfer
