module

public import QINilpotent.PaperI.HullClosure.System

/-! Paper I §2. On the compact family of smoothings, pointwise convergence
is precisely smooth convergence on compact sets in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull

open Module Set Filter Topology
open Cuts Mark Scaling Metric PaperII.Weak
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

namespace Atlas

omit [FiniteDimensional ℝ L] in
private theorem partial_jets {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → L → M} (h : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : Y × L => iteratedFDeriv ℝ n (f z.1) z.2) := by
  induction n with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ L M).symm.contDiff.comp h
  | succ n ih =>
    let F (z : Y × L) := iteratedFDeriv ℝ n (f z.1)
    have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => L) M).symm.contDiff.comp
      (hF.fderiv (n := ∞) contDiff_snd (by simp))

variable (law : smoothLaw e) (out : smoothLaw d) {A : Atlas L M}

/-- The global-coordinate expression for a local chart with centre `x` and value `y`. -/
noncomputable def localMap (e : ExpChart G L) (d : ExpChart H M)
    (x : L) (y : M) (p : A.Param) (t : L) :=
  d.product (y, value e d p (e.product (-x,t)))

include law out in
theorem local_jet (n : ℕ) :
    Continuous (fun z : A.Param × (L × M) =>
      iteratedFDeriv ℝ n (localMap e d z.2.1 z.2.2 z.1) z.2.1) := by
  apply (Homeomorph.sigmaProdDistrib (X := fun i => ↥(A.params i))
    (Y := L × M)).symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro i
  let R (z : (Fin i.val → L × M) × (L × M)) (t : L) :=
    d.product (z.2.2, centred e d z.1 (e.product (-z.2.1,t)))
  have hR : ContDiff ℝ ∞ (Function.uncurry R) := by
    let E := ((Fin i.val → L × M) × (L × M)) × L
    have hu : ContDiff ℝ ∞ (fun z : E => e.product (-z.1.2.1,z.2)) :=
      ContDiff.comp (g := e.product) law (contDiff_fst.snd.fst.neg.prodMk contDiff_snd)
    have hv : ContDiff ℝ ∞ (fun z : E => centred e d z.1.1 (e.product (-z.1.2.1,z.2))) :=
      ContDiff.comp (f := fun z : E => (z.1.1,e.product (-z.1.2.1,z.2)))
        (g := Function.uncurry (centred e d (n := i.val)))
        (centred_smooth law out) (contDiff_fst.fst.prodMk hu)
    exact ContDiff.comp (g := d.product)
      (f := fun z : E => (z.1.2.2,centred e d z.1.1 (e.product (-z.1.2.1,z.2)))) out (contDiff_fst.snd.snd.prodMk hv)
  have hc : Continuous (fun z : ↥(A.params i) × (L × M) =>
      ((z.1.val,z.2),z.2.1)) :=
    ((continuous_fst.subtypeVal).prodMk continuous_snd).prodMk continuous_snd.fst
  exact (partial_jets hR n).continuous.comp hc

end Atlas

namespace Family

variable [IsTopologicalGroup G] [IsTopologicalGroup H] {B : Set G} {R : Set H}
    (T : Family e d B R)

/-- Values in a single pair of exponential charts. -/
noncomputable def coordinates (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (t : L) :=
  d.exp.symm (f (e.exp t))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem identify (f : T.carrier) (x : L) (p : T.atlas.Param)
    (hp : ∀ t : L, ‖t‖ ≤ T.atlas.radius →
      d.exp.symm ((f.val (e.exp x))⁻¹ * f.val (e.exp x * e.exp t)) =
        Atlas.value e d p t) (n : ℕ) :
    iteratedFDeriv ℝ n (coordinates e d f.val) x =
      iteratedFDeriv ℝ n (Atlas.localMap e d x (coordinates e d f.val x) p) x := by
  have he : coordinates e d f.val =ᶠ[𝓝 x]
      Atlas.localMap e d x (coordinates e d f.val x) p := by
    have hc : Continuous (fun t => e.product (-x,t)) :=
      (show ContDiff ℝ ∞ e.product from T.law).continuous.comp
        (continuous_const.prodMk continuous_id)
    have h₀ : e.product (-x,x) = 0 := by
      rw [ExpChart.product,e.neg,inv_mul_cancel,log_one]
    have hn := hc.continuousAt (x := x)
    change Tendsto _ _ (𝓝 (e.product (-x,x))) at hn
    rw [h₀] at hn
    filter_upwards [hn (closedBall_mem_nhds (0:L) T.atlas.pos)] with t ht
    have ht' : ‖e.product (-x,t)‖ ≤ T.atlas.radius := by
      rwa [Set.mem_preimage,mem_closedBall,dist_zero_right] at ht
    rw [Atlas.localMap,← hp _ ht']
    simp only [coordinates,ExpChart.product,d.exp.apply_symm_apply,e.exp.apply_symm_apply,
      e.neg,mul_inv_cancel_left]
  exact (he.iteratedFDeriv ℝ n).eq_of_nhds

/-- Local parameters need not be unique. Project the closed graph of all
allowed parameters, on which the jet has a continuous formula. -/
theorem continuous_jet (n : ℕ) :
    Continuous (fun z : T.carrier × L =>
      iteratedFDeriv ℝ n (coordinates e d z.1.val) z.2) := by
  let X := T.carrier × L
  let P := T.atlas.Param
  have : CompactSpace P := T.atlas.compact_param
  let u (z : X) (t : L) :=
    d.exp.symm ((z.1.val (e.exp z.2))⁻¹ * z.1.val (e.exp z.2 * e.exp t))
  have ev := joint T.law T.out T.fits
  have base : Continuous (fun z : X => z.1.val (e.exp z.2)) :=
    ev.comp (continuous_fst.prodMk (e.exp.continuous.comp continuous_snd))
  have cu (t : L) : Continuous (fun z : X => u z t) :=
    d.exp.symm.continuous.comp (base.inv.mul (ev.comp
      (continuous_fst.prodMk ((e.exp.continuous.comp continuous_snd).mul continuous_const))))
  let D : Set (X × P) := {w | ∀ t, ‖t‖ ≤ T.atlas.radius →
    u w.1 t = Atlas.value e d w.2 t}
  have closed : IsClosed D := by
    unfold D
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun t => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq ((cu t).comp continuous_fst)
      ((Atlas.cont_value T.law T.out t).comp continuous_snd)
  let J (w : X × P) := iteratedFDeriv ℝ n
    (Atlas.localMap e d w.1.2 (coordinates e d w.1.1.val w.1.2) w.2) w.1.2
  have hJ : Continuous J := (Atlas.local_jet (A := T.atlas) T.law T.out n).comp
    (continuous_snd.prodMk (continuous_fst.snd.prodMk
      ((d.exp.symm.continuous.comp base).comp continuous_fst)))
  rw [continuous_iff_isClosed]
  intro C hC
  convert isClosedMap_fst_of_compactSpace _ (closed.inter (hC.preimage hJ)) using 1
  ext z
  constructor
  · intro h
    obtain ⟨p,hp⟩ := T.fits z.1.val z.1.property (e.exp z.2)
    exact ⟨(z,p),⟨hp,(congrArg (· ∈ C) (T.identify z.1 z.2 p hp n)).mp h⟩,rfl⟩
  · rintro ⟨⟨z,p⟩,⟨hp,h⟩,rfl⟩
    exact (congrArg (· ∈ C) (T.identify z.1 z.2 p hp n)).mpr h

/-- Pointwise convergence and smooth convergence on compact sets agree on
the given set of maps. Filters on the set test all nets, with no choice
of a countable dense subset. -/
def SmoothLimits (e : ExpChart G L) (d : ExpChart H M) (S : Set (G → H)) : Prop :=
  ∀ (l : Filter S) (g : S), (∀ x, Tendsto (fun f : S => f.val x) l (𝓝 (g.val x))) ↔
    ∀ n : ℕ, ∀ K : Set L, IsCompact K →
      TendstoUniformlyOn (fun f : S => iteratedFDeriv ℝ n (coordinates e d f.val))
        (iteratedFDeriv ℝ n (coordinates e d g.val)) l K

/-- On the compact family in §2 the two notions of convergence coincide. -/
theorem smooth_limits : SmoothLimits e d T.carrier := by
  intro l g
  let f : T.carrier → T.carrier := id
  constructor
  · intro h n
    have hf : Tendsto f l (𝓝 g) := tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr h)
    let J : C(T.carrier × L, L [×n]→L[ℝ] M) := ⟨_,T.continuous_jet n⟩
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      ((J.curry.continuous.tendsto g).comp hf)
  · intro h x
    let t := e.exp.symm x
    have ht := (h 0 {t} isCompact_singleton).tendsto_at (mem_singleton t)
    have h₀ := ((continuousMultilinearCurryFin0 ℝ L M).continuous.tendsto _).comp ht
    have h₁ := (d.exp.continuous.tendsto _).comp h₀
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply,coordinates,t,d.exp.apply_symm_apply,
      e.exp.apply_symm_apply] using h₁

end Family
end QINilpotent.PaperI.Hull
