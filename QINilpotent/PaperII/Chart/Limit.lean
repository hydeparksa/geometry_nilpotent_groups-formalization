module

public import QINilpotent.PaperII.Chart.Projection

/-! A transverse plane contracts towards the face. Work with
a limiting compact representative, without coordinates on the
Grassmannian. -/
@[expose] public section
namespace QINilpotent.PaperII.Chart
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem fixes_limit (t : Torus G T) (f : Exposes H r S) (h : Transverse (faceSpace S) F)
    {l : Filter ℝ} [l.NeBot] (d : l ≤ atTop) {k : ℝ → V →L[ℝ] V}
    (m : ∀ s, k s ∈ principal (K G))
    (q : ∀ s, push (flow H.val s) F = push (k s) (faceSpace S))
    (b : B ∈ principal (K G)) (c : Tendsto k l (𝓝 B)) :
    push (B†) (faceSpace S) = faceSpace S := by
  apply push_eq (adj_K (principal_sub _ b))
  intro x hx
  obtain ⟨v,hv⟩ := h.surjective (⟨x,hx⟩ : faceSpace S)
  let z (s : ℝ) := flow (H.val + (-r) • 1) s v.val
  have y : Tendsto z atTop (𝓝 x) := by
    have e : (faceSpace S).starProjection v.val = x := congrArg Subtype.val hv
    rw [← e]
    exact ((ContinuousLinearMap.apply ℝ V v.val).continuous.tendsto _).comp
      (f.contract t.toCommuting)
  have w : Continuous (fun p : (V →L[ℝ] V) × V => (p.1†) p.2) :=
    continuous_fst.star.clm_apply continuous_snd
  apply (faceSpace S).isClosed_of_finiteDimensional.mem_of_tendsto
    ((w.tendsto (B,x)).comp (c.prodMk_nhds (y.mono_left d)))
  apply Eventually.of_forall
  intro s
  change ((k s)†) (z s) ∈ _
  have g : z s ∈ push (flow H.val s) F := by
    unfold z
    rw [flow_shift,smul_apply]
    exact Submodule.smul_mem _ _ ⟨v.val,v.property,rfl⟩
  rw [q] at g
  obtain ⟨a,u,e⟩ := g
  rw [← e]
  change ((k s)† * k s) a ∈ _
  rw [(mem_K.mp (principal_sub _ (m s))).2]
  exact u

theorem hits (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (f : Exposes H r S) (h : Transverse (faceSpace S) F) (a : F ∈ orbit G (faceSpace S))
    (w : P ⊔ stabiliser G (faceSpace S) = alg G) :
    ∃ s, ∃ X ∈ P, push (flow H.val s) F = push (exp X) (faceSpace S) := by
  have lift (s : ℝ) : push (flow H.val s) F ∈ orbit (K G) (faceSpace S) := by
    rw [← compact t hg p f]
    obtain ⟨A,b,rfl⟩ := a
    exact ⟨_,principal_mul (hg.line_principal (t.le H.property) s) b,push_mul _ _ _⟩
  choose k m g using (fun s => show ∃ B, B ∈ principal (K G) ∧
    push (flow H.val s) F = push B (faceSpace S) from by
      obtain ⟨B,b,v⟩ := lift s
      exact ⟨B,b,v.symm⟩)
  let u := Ultrafilter.of (atTop : Filter ℝ)
  obtain ⟨B,b,d⟩ := hg.compact_principal.ultrafilter_le_nhds' (u.map k)
    (Ultrafilter.mem_map.mpr (show ∀ᶠ s in (u : Filter ℝ), k s ∈ principal (K G)
      from .of_forall m))
  have c : Tendsto k (u : Filter ℝ) (𝓝 B) := by rwa [Ultrafilter.coe_map] at d
  have v := fixes_limit t f h (Ultrafilter.of_le _) m g b c
  have z := c.mul_const (B†)
  rw [K_mul_adj (principal_sub _ b)] at z
  obtain ⟨s,o⟩ := (z.eventually (local_orbit hg w)).exists
  obtain ⟨X,x,r⟩ := o (operators_mul (mem_K.mp (principal_sub _ (m s))).1
    (mem_K.mp (adj_K (principal_sub _ b))).1)
  exact ⟨s,X,x,by rw [g,← r,push_mul,v]⟩

end QINilpotent.PaperII.Chart
