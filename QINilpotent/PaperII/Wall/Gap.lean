module

public import QINilpotent.PaperII.Wall.Pairing
public import QINilpotent.PaperII.Path.Conclusion

/-! Omitting a node of mark greater than one misses both the
first and the second descendants of a highest vector. -/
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

theorem dimension (g : Generated G D μ) (a : α ∈ active G D μ) (f : α ∈ J) :
    2 ≤ finrank ℝ (piece μ J) := by
  obtain ⟨x,m,n⟩ := mem_weights.mp g.highest.occurs
  obtain ⟨X,h,k⟩ := mem_adjointWeights.mp a.1.2
  have v := start_le μ J m
  exact two_le (Parabolic.preserves (AddSubmonoid.subset_closure f) h _ v) v
    (g.independent g.highest a h k m n)

theorem drop (g : Generated G D μ) (a : α ∈ nodes G D) (p : 1 < μ (coroot α))
    (f : α ∈ J) (i : I ⊆ nodes G D) (k : α ∉ I) :
    finrank ℝ ↥(piece μ J ⊓ piece μ I) + 2 ≤ finrank ℝ (piece μ J) := by
  obtain ⟨x,m,n⟩ := mem_weights.mp g.highest.occurs
  obtain ⟨X,u⟩ := unit_exists a.1
  have r := ne_of_positive a.1
  have z := raise_zero g.toChamber g.highest a.1.1 u.1 m
  have l := u.string g.toChamber r (mem_hSpace.mp m (coroot α)) z 1
  rw [pow_one,show (1+1 : ℕ) = 2 from rfl,pow_two,Nat.cast_one,one_add_one_eq_two] at l
  have w := g.move g.highest ((g.active_iff a.1).mpr (zero_lt_one.trans p)) u.1 u.ne m n
  have t : X (X x) ≠ 0 := by
    intro e
    have q : (X†) (X (X x)) = (2 * (μ (coroot α) - 1)) • X x := l
    rw [e,map_zero] at q
    exact (smul_ne_zero (mul_pos zero_lt_two (sub_pos.mpr p)).ne' w) q.symm
  obtain ⟨H,d⟩ := outside g.toChamber i
  have miss (ξ : T →ₗ[ℝ] ℝ) (q : ξ H ≠ 0) : μ - ξ ∉ Parabolic.weights μ I := by
    intro b
    have u := loss_vanish d.vanish b.2
    rw [sub_sub_cancel] at u
    exact q u
  have v : X x ∈ hSpace T (μ-α) := by rw [sub_eq_add_neg]; exact root_shift u.1 m
  have b : X (X x) ∈ hSpace T (μ-(α+α)) := by
    rw [← sub_sub,sub_eq_add_neg (μ-α)]
    exact root_shift u.1 v
  have q := Parabolic.preserves (μ := μ) (AddSubmonoid.subset_closure f) u.1
  have c := q _ (start_le _ _ m)
  have e := d.unit _ a k
  refine Path.gains_two c (q _ c) (off_face g.torus.toCommuting (miss α (by rw [e]; norm_num)) v)
    (off_face g.torus.toCommuting (miss (α+α) (by rw [LinearMap.add_apply,e]; norm_num)) b)
    (line_pair v w b t ?_)
  exact fun h => r (add_eq_left.mp (sub_right_inj.mp h).symm)

theorem wide_of_drop (g : Generated G D μ) (j : J ⊆ nodes G D)
    (h : ∀ α ∈ J, ∀ I ⊆ nodes G D, α ∉ I →
      finrank ℝ ↥(piece μ J ⊓ piece μ I) + 2 ≤ finrank ℝ (piece μ J)) :
    Wide G D μ J := by
  intro A k I n
  have i : I ⊆ nodes G D := nodes_image g.toChamber k j
  have f : ¬ J ⊆ I := by
    intro z
    apply n
    apply Submodule.eq_of_le_of_finrank_le (piece_mono z)
    have t : push A (piece μ J) = piece μ I := FaceOrbit.translate g k J
    rw [← t,push_finrank k]
  obtain ⟨α,a,b⟩ := Set.not_subset.mp f
  rw [← intersection g j i]
  exact h α a I i b

theorem wide (g : Generated G D μ) (a : α ∈ nodes G D) (p : 1 < μ (coroot α)) :
    Wide G D μ {α} := by
  apply wide_of_drop g (singleton_subset_iff.mpr a)
  rintro _ rfl I i k
  exact drop g a p (mem_singleton _) i k

theorem wide_fixed
    (f : ∀ A, ∀ k : A ∈ operators (Mstar G D), (mem_Mstar.mp k).1.twist α = α) :
    Wide G D μ {α} := by
  intro A k I n
  exact (n (by unfold I; rw [image_singleton,f A k])).elim

end QINilpotent.PaperII.Wall
