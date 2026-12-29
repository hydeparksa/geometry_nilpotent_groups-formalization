module

public import QINilpotent.PaperII.Orbit.Transverse

/-! The transverse part of the compact orbit is exactly the lowering
chart. Follow the D-flow into the local chart and conjugate back. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

open NormedSpace

theorem hits_chart (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D) (u : Highest G D μ)
    (h : Transverse (hSpace T μ) F) (e : F ≤ converging D μ)
    (q : ∀ s, push (flow D.val s) F ∈ orbit (K G) (hSpace T μ)) :
    ∃ s, ∃ X ∈ lowering G D, push (flow D.val s) F = push (exp X) (hSpace T μ) := by
  choose k m g using (fun s =>
    show ∃ B, B ∈ principal (K G) ∧ push (flow D.val s) F = push B (hSpace T μ) from by
      obtain ⟨B,b,v⟩ := q s
      exact ⟨B,b,v.symm⟩)
  let f := Ultrafilter.of (atTop : Filter ℝ)
  obtain ⟨B,b,d⟩ := hg.compact_principal.ultrafilter_le_nhds' (f.map k)
    (Ultrafilter.mem_map.mpr (show ∀ᶠ s in (f : Filter ℝ), k s ∈ principal (K G)
      from .of_forall m))
  have c : Tendsto k (f : Filter ℝ) (𝓝 B) := by rwa [Ultrafilter.coe_map] at d
  have w := limit_stabilises h e (Ultrafilter.of_le _) m g b c
  have z := c.mul_const (B†)
  rw [K_mul_adj (principal_sub _ b)] at z
  obtain ⟨s,o⟩ := (z.eventually (lower_near t hg r u)).exists
  obtain ⟨X,x,v⟩ := o (operators_mul (mem_K.mp (principal_sub _ (m s))).1
    (mem_K.mp (adj_K (principal_sub _ b))).1)
  exact ⟨s,X,x,by rw [g,← v,push_mul,w]⟩

theorem transverse_lower (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ) (a : F ∈ orbit G (hSpace T μ))
    (h : Transverse (hSpace T μ) F) : ∃ X ∈ lowering G D, F = push (exp X) (hSpace T μ) := by
  obtain ⟨A,b,rfl⟩ := a
  have e : push A (hSpace T μ) ≤ converging D μ :=
    push_le.mpr (fun _ x => cyclic_converges t hg p r u (mem_cyclic b x))
  have q (s : ℝ) : push (flow D.val s) (push A (hSpace T μ)) ∈ orbit (K G) (hSpace T μ) := by
    rw [← orbit_eq t hg p r u]
    exact ⟨_,principal_mul (hg.line_principal (t.le D.property) s) b,push_mul _ _ _⟩
  obtain ⟨s,X,x,v⟩ := hits_chart t hg r u h e q
  have d : D.val ∈ preserving (hSpace T μ) := fun _ h => by
    rw [mem_hSpace.mp h D]; exact Submodule.smul_mem _ _ h
  have z := congrArg (push (flow D.val (-s))) v
  rw [← push_mul,← flow_add,neg_add_cancel,flow_unit,push_one,← push_mul,exp_turn,
    push_mul,push_flow d] at z
  exact ⟨_,turn_lower x (-s),z⟩

theorem red_chart (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ) :
    {F ∈ orbit (K G) (hSpace T μ) | Transverse (hSpace T μ) F} =
      (fun X => push (exp X) (hSpace T μ)) '' (lowering G D : Set _) := by
  rw [← orbit_eq t hg p r u]
  ext F
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨X,x,v⟩ := transverse_lower t hg p r u a h
    exact ⟨X,x,v.symm⟩
  · rintro ⟨X,x,rfl⟩
    exact ⟨⟨_,hg.exp_principal (raising_le _ _ x),rfl⟩,lower_transverse t hg p u x⟩

end QINilpotent.PaperII.Orbit
