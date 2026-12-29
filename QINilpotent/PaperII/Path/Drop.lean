module

public import QINilpotent.PaperII.Path.Levels
public import QINilpotent.PaperII.Span.Plane

/-! Omitting one node misses both the middle and the bottom
of this string, even if further nodes are added elsewhere. -/
@[expose] public section
namespace QINilpotent.PaperII.Path
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem gains_two (hx : x ∈ E) (hy : y ∈ E) (a : x ∈ Fᗮ) (b : y ∈ Fᗮ)
    (w : LinearIndependent ℝ ![x,y]) : finrank ℝ (E ⊓ F : Submodule ℝ V) + 2 ≤ finrank ℝ E := by
  let W := E ⊓ Fᗮ
  have l : 2 ≤ finrank ℝ W := two_le ⟨hx,a⟩ ⟨hy,b⟩ w
  have t := Submodule.finrank_sup_add_finrank_inf_eq (E ⊓ F) W
  have d : Disjoint (E ⊓ F) W := Submodule.disjoint_def.mpr fun v m n =>
    inner_self_eq_zero.mp (n.2 _ m.2)
  rw [d.eq_bot,finrank_bot,add_zero] at t
  exact (Nat.add_le_add_left l _).trans (t.ge.trans
    (Submodule.finrank_mono (sup_le inf_le_left inf_le_left)))

theorem Route.outside (p : Route G D α J η) (c : Chamber G D)
    (b : β ∈ J) (i : I ⊆ Diagram.nodes G D) (n : β ∉ I) :
    ∃ H, (∀ γ ∈ I, γ H = 0) ∧ η H = 1 := by
  obtain ⟨H,d⟩ := Parabolic.outside c (J := Diagram.nodes G D \ {β}) sdiff_subset
  have m (γ) (a : γ ∈ Diagram.nodes G D) (k : γ ≠ β) : γ H = 0 := d.vanish _ ⟨a,k⟩
  refine ⟨H,fun γ a => m γ (i a) (fun e => n (e ▸ a)),?_⟩
  rw [p.coefficient b (fun γ a => m _ (p.nodes a))]
  exact d.unit _ (p.nodes b) (fun h => h.2 rfl)

theorem Marked.drop (p : Marked G D μ α J η) (b : β ∈ J) (i : I ⊆ nodes G D) (n : β ∉ I) :
    finrank ℝ (piece μ J ⊓ piece μ I : Submodule ℝ V) + 2 ≤ finrank ℝ (piece μ J) := by
  obtain ⟨X,u⟩ := unit_exists p.shape.root
  obtain ⟨x,m,nx⟩ := mem_weights.mp p.highest.occurs
  obtain ⟨v,f,w,h⟩ := p.string u m nx
  obtain ⟨H,d,e⟩ := p.route.outside p.toChamber b i n
  have miss (ξ : T →ₗ[ℝ] ℝ) (q : ξ H ≠ 0) : μ - ξ ∉ Parabolic.weights μ I := by
    intro k
    have r := loss_vanish d k.2
    rw [sub_sub_cancel] at r
    exact q r
  have t := p.torus.toCommuting
  have s := preserves (μ := μ) p.route.loss u.1
  have l : X x ∈ piece μ J := s _ (start_le μ J m)
  refine gains_two l (s _ l) (off_face t (miss η (by rw [e]; norm_num)) v)
    (off_face t (miss (η+η) (by rw [LinearMap.add_apply,e]; norm_num)) w)
    (line_pair v f w h ?_)
  intro r
  have q := sub_right_inj.mp r
  exact ne_of_positive p.shape.root (add_eq_left.mp q.symm)

end QINilpotent.PaperII.Path
