module

public import QINilpotent.PaperI.HullNet.Packing

/-! A fixed neighbourhood of every basepoint admits a finite list of sites. One cut-off is identically one there. All potentially non-zero cut-offs are retained. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

variable [FiniteDimensional ℝ L]

noncomputable def bump (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] : ContDiffBump (0 : L) := ⟨1,2,zero_lt_one,by norm_num⟩

noncomputable def weight (e : ExpChart G L) (x y : G) : ℝ :=
  bump L (e.exp.symm (y⁻¹*x))

structure Grid (e : ExpChart G L) where
  sites : Set G
  radius : ℝ
  pos : 0 < radius
  window : Set G
  compact : IsCompact window
  count : ℕ
  near : G → Finset G
  card : ∀ x, (near x).card ≤ count
  located : ∀ x y, y ∈ near x ↔ y ∈ sites ∧ x⁻¹*y ∈ window
  anchor : ∀ x, ∃ y ∈ sites, ∀ t : L, ‖t‖ ≤ radius → weight e (x * e.exp t) y = 1
  covers : ∀ x y, y ∈ sites → ∀ t : L, ‖t‖ ≤ radius →
    weight e (x * e.exp t) y ≠ 0 → y ∈ near x

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem log_one (e : ExpChart G L) : e.exp.symm 1 = 0 := e.exp.symm_apply_eq.mpr e.zero.symm

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem log_inv (e : ExpChart G L) (x : G) : e.exp.symm x⁻¹ = -e.exp.symm x := by
  apply e.exp.injective
  simp only [e.neg,e.exp.apply_symm_apply]

theorem grid_exists (e : ExpChart G L) : Nonempty (Grid e) := by
  let T := e.exp.symm ⁻¹' closedBall (0:L) 1
  have hn : T ∈ 𝓝 (1:G) := e.exp.symm.continuous.continuousAt.preimage_mem_nhds
    (by rw [log_one]; exact closedBall_mem_nhds _ zero_lt_one)
  obtain ⟨V,hV,dbl⟩ := exists_nhds_one_split hn
  obtain ⟨r,hr,inV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show e.exp ⁻¹' V ∈ 𝓝 (0:L) from e.exp.continuous.continuousAt.preimage_mem_nhds
      (by rwa [e.zero]))
  let U := e.exp.symm ⁻¹' closedBall (0:L) r
  have hU : U ∈ 𝓝 (1:G) := e.exp.symm.continuous.continuousAt.preimage_mem_nhds
    (by rw [log_one]; exact closedBall_mem_nhds _ hr)
  have incl : U ⊆ V := by
    intro x hx
    simpa only [Set.mem_preimage,e.exp.apply_symm_apply] using inV hx
  have symm : ∀ y ∈ U, y⁻¹ ∈ U := by
    intro y
    simp only [U,Set.mem_preimage,log_inv,mem_closedBall,dist_zero_right,norm_neg]
    exact id
  obtain ⟨S,sep,cov⟩ := separated (mem_of_mem_nhds hU) symm
  let W := (e.exp '' closedBall (0:L) r) * (e.exp '' closedBall (0:L) 2)⁻¹
  have hc : IsCompact W := ((isCompact_closedBall _ _).image e.exp.continuous).mul
    ((isCompact_closedBall _ _).image e.exp.continuous).inv
  obtain ⟨N,hn⟩ := packing hU hc sep
  choose near card loc using hn
  refine ⟨S,r,hr,W,hc,N,near,card,loc,?_,?_⟩
  · intro x
    obtain ⟨y,hy,inU⟩ := cov x
    refine ⟨y,hy,fun t ht => (bump L).one_of_mem_closedBall ?_⟩
    rw [← mul_assoc]
    exact dbl _ (incl inU) _ (inV (mem_closedBall.mpr (by rwa [dist_zero_right])))
  · intro x y hy t ht hw
    refine (loc x y).mpr ⟨hy,?_⟩
    have hg : e.exp.symm (y⁻¹*(x*e.exp t)) ∈ closedBall (0:L) 2 :=
      mem_closedBall.mpr (le_of_not_ge fun h => hw ((bump L).zero_of_le_dist h))
    have hg' := mem_image_of_mem e.exp hg
    rw [e.exp.apply_symm_apply] at hg'
    have hm := Set.mul_mem_mul (mem_image_of_mem e.exp
      (show t ∈ closedBall (0:L) r from mem_closedBall.mpr (by rwa [dist_zero_right])))
      (Set.inv_mem_inv.mpr hg')
    simpa only [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul] using hm

end QINilpotent.PaperI.Hull
