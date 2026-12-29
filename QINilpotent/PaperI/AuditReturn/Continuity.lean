module

public import QINilpotent.PaperI.AreaAuxiliary.Cost

/-! Paper I §4. An additive increment whose restrictions to the generating flows are differentiable is continuous on the free group. The graph over each compact word ball is compact. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

theorem action_in_two (h : S.Strong) :
    Continuous (fun z : G × Hilbert μ => S.T z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ha := (((h z.2).comp continuous_fst).tendsto z).dist
    (tendsto_const_nhds (x := S.T z.1 z.2))
  have hb := (continuous_snd.tendsto z).dist (tendsto_const_nhds (x := z.2))
  apply squeeze_zero (fun g => dist_nonneg) _ (by simpa only [Function.comp_apply,dist_self,add_zero] using hb.add ha)
  intro g
  apply (dist_triangle _ (S.T g.1 z.2) _).trans
  rw [dist_eq_norm,← map_sub,S.norm,← dist_eq_norm]

omit [Group G] in
theorem continuousOfGraph {K : Set G}
    (h : IsCompact ((fun g => (g,f g)) '' K)) : ContinuousOn f K := by
  rw [continuousOn_iff_isClosed]
  intro D hD
  have i := (h.inter_right (hD.preimage continuous_snd)).image continuous_fst
  refine ⟨_,i.isClosed,?_⟩
  ext g
  constructor
  · exact fun hg => ⟨⟨(g,f g),⟨⟨g,hg.2,rfl⟩,hg.1⟩,rfl⟩,hg.2⟩
  · rintro ⟨⟨_,⟨⟨g,hg,rfl⟩,h⟩,rfl⟩,_⟩
    exact ⟨h,hg⟩

variable [IsTopologicalGroup G] [Fintype ι]

omit [IsTopologicalGroup G] in
theorem compact_steps_graph (vel : ∀ j, Areas.Velocity e S (w j) f (α j)) :
    IsCompact ((fun g => (g,f g)) '' Powers.steps e w) := by
  rw [Powers.steps,image_insert_eq,image_iUnion]
  apply IsCompact.insert
  refine isCompact_iUnion fun j => ?_
  rw [image_image]
  apply isCompact_Icc.image
  refine (e.exp.continuous.comp (continuous_id.smul continuous_const)).prodMk ?_
  rw [continuous_iff_continuousAt]
  intro t
  have d := Areas.line_derivative (h := fun y => S.T y (α j)) (vel j) 1 t
  have hd := d.continuousAt
  change ContinuousAt (fun s : ℝ => f (1*e.exp (s • w j))) t at hd
  simpa only [one_mul] using hd

theorem compact_word_graph (h : S.Strong) (add : Scaling.Additive S f)
    (vel : ∀ j, Areas.Velocity e S (w j) f (α j)) (n : ℕ) :
    IsCompact ((fun g => (g,f g)) '' Powers.steps e w ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isCompact_singleton.image_of_continuousOn (continuousOn_singleton _ _)
  | succ n ih =>
    let U : (G × Hilbert μ) × (G × Hilbert μ) → G × Hilbert μ :=
      fun z => (z.1.1 * z.2.1,z.1.2 + S.T z.1.1 z.2.2)
    have hu : Continuous U :=
      (continuous_fst.fst.mul continuous_snd.fst).prodMk (continuous_fst.snd.add
        ((action_in_two h).comp (continuous_fst.fst.prodMk continuous_snd.snd)))
    have hh := (ih.prod (compact_steps_graph vel)).image hu
    rw [pow_succ]
    convert hh using 1
    ext z
    constructor
    · rintro ⟨_,⟨g,hg,t,ht,rfl⟩,rfl⟩
      exact ⟨((g,f g),(t,f t)),⟨⟨g,hg,rfl⟩,⟨t,ht,rfl⟩⟩,Prod.ext rfl (add _ _).symm⟩
    · rintro ⟨⟨_,_⟩,⟨⟨g,hg,rfl⟩,⟨t,ht,rfl⟩⟩,rfl⟩
      exact ⟨_,Set.mul_mem_mul hg ht,Prod.ext rfl (add _ _)⟩

variable [FiniteDimensional ℝ L] (H : Stratified e δ i c) (v : Basis ι ℝ V)

include H in
theorem continuous_increment (h : S.Strong) (add : Scaling.Additive S f)
    (vel : ∀ j, Areas.Velocity e S (i (v j)) f (α j)) : Continuous f := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K,k,hK⟩ := exists_compact_mem_nhds x
  obtain ⟨n,s⟩ := Powers.steps_compact_box H v k
  exact (continuousOfGraph (compact_word_graph h add vel n)).continuousAt (mem_of_superset hK s)

end QINilpotent.PaperI.Returns
