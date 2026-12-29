module

public import QINilpotent.PaperII.Differentiation.Tangent
public import QINilpotent.PaperII.Weak.Liouville

/-! At a density point the projected increment of a blow-up is
independent both of the translated base point and of the choice of
blow-up. A countable dense family of directions suffices. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Metric Topology Set NNReal TopologicalSpace

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)
    {F A B : G → G} {x u : G}

theorem projected_rescale (F : G → G) (x : G) {r : ℝ} (hr : 0 < r) (y : G) :
    P.p (rescale D F x r y) = r⁻¹ • (P.p (F (x * D.δ r y)) - P.p (F x)) := by
  rw [eq_inv_smul_iff₀ hr.ne',← P.scale hr,rescale,MulEquiv.apply_symm_apply,
    P.add,P.inv,neg_add_eq_sub]

variable [IsIsometricSMul G G] [IsTopologicalGroup G] {P}

theorem tangentMap.slope (hf : LocallyLipschitz F) (ha : tangentMap D F x A)
    {a : V} {ε δ : ℝ} (pos : 0 < δ)
    (full : fills D (slopeSet D (P.p ∘ F) u a ε δ) x) (y : G) :
    dist (P.p (A (y*u)) - P.p (A y)) a ≤ ε := by
  obtain ⟨l,hl,le,lim⟩ := ha.subfilter
  let R := l ×ˢ 𝓝 y
  have pos' : ∀ᶠ p in R, 0 < p.1 ∧ p.1 < δ :=
    (tendsto_fst.eventually (le (Ioo_mem_nhdsGT pos)) : ∀ᶠ p in R, p.1 ∈ Ioo 0 δ)
  have conv (w : ℝ × G → G) (z : G) (hw : Tendsto w R (𝓝 z)) :
      Tendsto (fun p => P.p (rescale D F x p.1 (w p))) R (𝓝 (P.p (A z))) :=
    (P.cont.tendsto _).comp (rescale_variable_local hf (tendsto_fst.mono_right le)
      ((lim z).comp tendsto_fst) hw)
  have h := (conv (fun p => p.2 * u) (y*u) (tendsto_snd.mul_const _)).sub
    (conv Prod.snd y tendsto_snd)
  apply isClosed_closedBall.mem_of_frequently_of_tendsto _ h
  apply ((full.frequently le y).and_eventually pos').mono
  rintro ⟨r,z⟩ ⟨hz,hr,hd⟩
  have good := hz r hr hd
  simp only [Function.comp_apply] at good
  simp only [mem_closedBall,projected_rescale P F x hr,map_mul,← mul_assoc,← smul_sub,
    sub_sub_sub_cancel_right]
  exact good

theorem goodDirection.compare (hf : LocallyLipschitz F) (h : goodDirection D (P.p ∘ F) x u)
    (ha : tangentMap D F x A) (hb : tangentMap D F x B) (y : G) :
    P.p (A (y*u)) - P.p (A y) = P.p (B u) := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨a,δ,hδ,full⟩ := h (ε/2) (half_pos pos)
  have left := ha.slope hf hδ full y
  have right := hb.slope hf hδ full 1
  rw [one_mul,hb.one,P.one,sub_zero] at right
  exact (dist_triangle_right _ _ a).trans (by rw [zero_add]; linarith)

def uniqueIncrements (P : Horizontal e D V) (F : G → G) (x : G) : Prop :=
  ∀ ⦃A B⦄, tangentMap D F x A → tangentMap D F x B → ∀ v y,
    P.p (A (y * P.lift v)) - P.p (A y) = P.p (B (P.lift v))

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] (μ : Measure G) [IsHaarMeasure μ] (P)

theorem ae_uniqueIncrements (hf : LocallyLipschitz F) : ∀ᵐ x ∂μ, uniqueIncrements P F x := by
  obtain ⟨_,lip⟩ := P.proj_lip
  have conull := ae_all_iff.mpr fun n => ae_goodDirection μ P (lip.locallyLipschitz.comp hf) (denseSeq V n)
  filter_upwards [conull] with x hx
  intro A B ha hb v y
  have c : Continuous P.lift := e.exp.continuous.comp P.incl.continuous_of_finiteDimensional
  obtain ⟨_,la⟩ := ha.exists_lip hf
  obtain ⟨_,lb⟩ := hb.exists_lip hf
  have l := P.cont.comp la.continuous
  have r := P.cont.comp lb.continuous
  have eq := (denseRange_denseSeq V).equalizer
    ((l.comp (continuous_const.mul c)).sub (continuous_const (y := P.p (A y))))
    (r.comp c) (funext fun n => (hx n).compare hf ha hb y)
  exact congrFun eq v

end QINilpotent.PaperII
