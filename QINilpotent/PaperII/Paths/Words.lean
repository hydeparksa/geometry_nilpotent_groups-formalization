module

public import QINilpotent.PaperII.Energy.Reduction

/-! Finite products of horizontal segments. A bound on the number of
segments and on their sizes can be imposed uniformly on compact sets. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {x y : G} {m n : ℕ} {a b : ℝ}

def words (P : Horizontal e D V) (a : ℝ) : ℕ → Set G
  | 0 => {1}
  | n+1 => {z | ∃ x ∈ words P a n, ∃ v : V, ‖v‖ ≤ a ∧ x * P.lift v = z}

theorem words_one (P : Horizontal e D V) (a : ℝ) : (1 : G) ∈ words P a 0 := by
  simp [words]

theorem words_step (hx : x ∈ words P a n) {v : V} (hv : ‖v‖ ≤ a) :
    x * P.lift v ∈ words P a (n+1) := ⟨x,hx,v,hv,rfl⟩

theorem words_lift (P : Horizontal e D V) {v : V} (hv : ‖v‖ ≤ a) :
    P.lift v ∈ words P a 1 := by simpa using words_step (words_one P a) hv

theorem words_size (h : a ≤ b) : words P a n ⊆ words P b n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rintro z ⟨x,hx,v,hv,rfl⟩
    exact words_step (ih hx) (hv.trans h)

theorem words_length (ha : 0 ≤ a) : Monotone (words P a) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  simpa only [Horizontal.lift,map_zero,e.zero,mul_one] using
    words_step hx (show ‖(0 : V)‖ ≤ a by simpa)

theorem words_mul (hx : x ∈ words P a m) (hy : y ∈ words P a n) :
    x * y ∈ words P a (m+n) := by
  induction n generalizing y with
  | zero => rw [show y = 1 from hy,mul_one,add_zero]; exact hx
  | succ n ih =>
    obtain ⟨z,hz,v,hv,rfl⟩ := hy
    rw [← mul_assoc,← add_assoc]
    exact words_step (ih hz) hv

theorem words_inv (hx : x ∈ words P a n) : x⁻¹ ∈ words P a n := by
  induction n generalizing x with
  | zero => rw [show x = 1 from hx,inv_one]; exact words_one P _
  | succ n ih =>
    obtain ⟨z,hz,v,hv,rfl⟩ := hx
    rw [mul_inv_rev,show (P.lift v)⁻¹ = P.lift (-v) by simp [Horizontal.lift,e.neg],
      Nat.add_comm]
    exact words_mul (words_lift P (by simpa using hv)) (ih hz)

theorem words_scale (hb : 0 < b) (hx : x ∈ words P a n) :
    D.δ b x ∈ words P (b*a) n := by
  induction n generalizing x with
  | zero => rw [show x = 1 from hx,map_one]; exact words_one P _
  | succ n ih =>
    obtain ⟨z,hz,v,hv,rfl⟩ := hx
    rw [map_mul,show D.δ b (P.lift v) = P.lift (b • v) from P.dilate hb v]
    exact words_step (ih hz) (by rw [norm_smul,Real.norm_of_nonneg hb.le]; gcongr)

theorem words_cover (gen : generates P) :
    ⋃ j : ℕ × ℕ, words P j.1 j.2 = univ := by
  apply eq_univ_of_forall
  intro x
  rw [mem_iUnion]
  have hx : x ∈ Subgroup.closure (P.lines ⊤).generators := by rw [gen]; exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | one => exact ⟨(0,0),words_one P 0⟩
  | mem y hy =>
    obtain ⟨v,_,rfl⟩ := (P.mem_generators ⊤).mp hy
    obtain ⟨n,hn⟩ := exists_nat_gt ‖v‖
    exact ⟨(n,1),words_lift P hn.le⟩
  | inv _ _ ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j,words_inv hj⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨⟨a,n⟩,hn⟩ := ih
    obtain ⟨⟨b,m⟩,hm⟩ := jh
    exact ⟨(max a b,n+m),words_mul (words_size (Nat.cast_le.mpr (le_max_left a b)) hn)
      (words_size (Nat.cast_le.mpr (le_max_right a b)) hm)⟩

variable [IsTopologicalGroup G] [FiniteDimensional ℝ V]

theorem words_compact (P : Horizontal e D V) (a : ℝ) (n : ℕ) :
    IsCompact (words P a n) := by
  induction n with
  | zero => rw [words]; exact isCompact_singleton
  | succ n ih =>
    let u (z : G × V) := z.1 * P.lift z.2
    have hu : Continuous u := continuous_fst.mul
      (e.exp.continuous.comp (P.incl.continuous_of_finiteDimensional.comp continuous_snd))
    have eq : words P a (n+1) = u '' (words P a n ×ˢ closedBall (0 : V) a) := by
      ext z
      constructor
      · rintro ⟨x,hx,v,hv,rfl⟩
        exact ⟨(x,v),⟨hx,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩
      · rintro ⟨⟨x,v⟩,⟨hx,hv⟩,rfl⟩
        exact words_step hx (mem_closedBall_zero_iff.mp hv)
    rw [eq]
    exact (ih.prod (isCompact_closedBall _ _)).image hu

variable [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem words_ball (gen : generates P) (R : ℝ) :
    ∃ (n : ℕ) (a T : ℝ), 0 < a ∧ 1 ≤ T ∧
      closedBall (1 : G) R ⊆ words P a n ∧ words P a n ⊆ ball (1 : G) T := by
  obtain ⟨j,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun j : ℕ × ℕ => (words_compact P j.1 j.2).isClosed) (words_cover gen)
  obtain ⟨s,hs,inc⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have bound : closedBall (1 : G) s ⊆ words P j.1 (j.2+j.2) := by
    intro g hg
    have mem : y*g ∈ closedBall y s := by
      simpa using (show dist (y*g) (y*1) ≤ s by rw [dist_mul_left]; exact hg)
    simpa using words_mul (words_inv (interior_subset hy)) (inc mem)
  let r := (|R| + 1)/s
  have hr : 0 < r := by unfold r; positivity
  let a := r * j.1 + 1
  obtain ⟨T,ht⟩ := (words_compact P a (j.2+j.2)).isBounded.subset_ball 1
  refine ⟨_,a,max 1 T,by unfold a; positivity,le_max_left _ _,?_,
    ht.trans (ball_subset_ball (le_max_right _ _))⟩
  intro x hx
  have small : (D.δ r).symm x ∈ closedBall (1 : G) s := by
    rw [mem_closedBall,← mul_le_mul_iff_right₀ hr,← D.scale hr,
      MulEquiv.apply_symm_apply,map_one,show r*s = |R| + 1 from div_mul_cancel₀ _ hs.ne']
    exact (mem_closedBall.mp hx).trans ((le_abs_self R).trans (lt_add_one _).le)
  exact words_size (lt_add_one _).le (by simpa using words_scale hr (bound small))

end QINilpotent.PaperII.Energy
