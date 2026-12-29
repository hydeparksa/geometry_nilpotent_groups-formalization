module

public import QINilpotent.PaperII.Wall.Identity

/-! A positive multiple after raising and evaluation gives a
positive Frobenius pairing. Both contradictions of mult:wall use
this observation. -/
@[expose] public section
namespace QINilpotent.PaperII.Wall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit FirstRow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {g : Generated G D μ} {o : Outside G D J H}

theorem pairing (g : Generated G D μ) (m : x ∈ hSpace T μ) (n : x ≠ 0)
    (a : X ∈ rootSpace G T (-α)) (h : β ∈ active G D μ)
    (b : Y ∈ rootSpace G T (-β)) (k : Y ≠ 0)
    (z : Z ∈ rootSpace G T (-(α+β))) (p : 0 < r)
    (e : br (X†) Z x = r • Y x) : 0 < frob Z (br X Y) := by
  have t : br (X†) Z = r • Y := by
    apply sub_eq_zero.mp
    by_contra v
    have q := g.move g.highest h
      (Submodule.sub_mem _ (returning g.toChamber a z) (Submodule.smul_mem _ r b)) v m n
    exact q (sub_eq_zero.mpr e)
  have f := frob_br (X†) Z Y
  rw [ContinuousLinearMap.adjoint_adjoint,t,map_smul,LinearMap.smul_apply,smul_eq_mul] at f
  rw [← f]
  exact mul_pos p (frob_pos k)

theorem second (g : Generated G D μ) (a : α ∈ positive G D)
    (p : 1 < μ (coroot α)) (m : x ∈ hSpace T μ) (n : x ≠ 0) :
    ¬ Reached G μ (α+α) x := by
  intro u
  obtain ⟨X,h⟩ := unit_exists a
  have d := ne_of_positive a
  have k := raise_zero g.toChamber g.highest a.1 h.1 m
  have f := h.string g.toChamber d (mem_hSpace.mp m (coroot α)) k 1
  rw [pow_one,show (1+1 : ℕ) = 2 from rfl,pow_two,Nat.cast_one,one_add_one_eq_two] at f
  have v : X (X x) ∈ hSpace T (μ - (α+α)) := by
    rw [show μ - (α+α) = μ + -α + -α by abel]
    exact root_shift h.1 (root_shift h.1 m)
  obtain ⟨Z,z,e⟩ := u _ v
  have t := pairing g m n h.1 ((g.active_iff a).mpr (zero_lt_one.trans p)) h.1 h.ne z
    (mul_pos zero_lt_two (sub_pos.mpr p)) (by
      change (X†) (Z x) - Z ((X†) x) = _
      rw [e,k,map_zero,sub_zero]
      exact f)
  rw [br_eq,sub_self,map_zero] at t
  exact lt_irrefl _ t

theorem swap (g : Generated G D μ) (m : x ∈ hSpace T μ)
    (h : X ∈ rootSpace G T (-α)) (p : α ∈ active G D μ)
    (b : br (X†) Y = 0) (e : Z x = Y (X x)) :
    br (X†) Z x = (frob X X * μ (sharp T α)) • Y x := by
  change (X†) (Z x) - Z ((X†) x) = _
  have c := raise_zero g.toChamber g.highest p.1.1 h m
  have l := apply_br b (X x)
  rw [e,c,map_zero,sub_zero,l,show (0 : V →L[ℝ] V) (X x) = 0 from rfl,add_zero,up g.toChamber h m c,map_smul]

theorem Witness.mixed (w : Witness G D μ J x γ Y) (g : Generated G D μ)
    (j : J ⊆ nodes G D) (m : x ∈ hSpace T μ) (n : x ≠ 0)
    (a : α ∈ J) (p : α ∈ active G D μ) (b : γ ∈ active G D μ) : False := by
  obtain ⟨X,h,k⟩ := mem_adjointWeights.mp p.1.2
  have v : X x ∈ hSpace T (μ-α) := by rw [sub_eq_add_neg]; exact root_shift h m
  have r := AddSubmonoid.subset_closure a
  obtain ⟨Z,z,e⟩ := w.image _ r _ v
  have q : 0 < (μ-α) (sharp T γ) := by
    rw [LinearMap.sub_apply]
    exact sub_pos.mpr ((w.node g j a).trans_lt b.2)
  have f := pairing g m n w.root p h k z (mul_pos (frob_pos w.ne) q)
    (w.returned g m r v e)
  rw [add_comm γ α] at z
  have d := pairing g m n h b w.root w.ne z (mul_pos (frob_pos k) p.2)
    (swap g m h p (w.commutes _ a _ h) e)
  rw [br_skew,map_neg] at d
  exact f.not_ge (neg_pos.mp d).le

end QINilpotent.PaperII.Wall
