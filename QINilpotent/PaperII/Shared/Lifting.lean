module

public import QINilpotent.PaperII.Shared.LinearSystem

/-! Paper II §2, uniqueness of the normalised lift. If p ∘ B = p,
the differential fixes every horizontal generator. Applying the coset
argument to one line at a time gives the identical assertion for B
on every translate. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Topology NNReal

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}

theorem generates.unique (gen : generates P) {F : G → G} (one : F 1 = 1)
    (step : ∀ v x, F (x * P.lift v) = F x * P.lift v) : ∀ x, F x = x := by
  let f := fun x => F x * x⁻¹
  have inc : (P.lines ⊤).generators ⊆ (periods f : Set G) := by
    intro g hg
    obtain ⟨v,_,rfl⟩ := (P.mem_generators ⊤).mp hg
    intro x
    simp [f,step,mul_assoc]
  have all := (Subgroup.closure_le _).mpr inc
  rw [show Subgroup.closure _ = ⊤ from gen] at all
  intro x
  have h : f (1 * x) = f 1 := all (Subgroup.mem_top x) 1
  simpa [f,one,mul_inv_eq_one] using h

theorem blockAt.identity {F : G → G} {x : G} {a : V →ₗ[ℝ] V}
    (h : blockAt P F x a) (hp : ∀ y, P.p (F y) = P.p y) : a = LinearMap.id := by
  obtain ⟨A,lim,_,lift⟩ := h
  have eq (y : G) : P.p (increment F x y) = P.p y := by
    simp [increment,P.add,P.inv,hp]
  ext v
  have h := identify_increment (k := 1) lim P.cont
    (fun r hr y => by rw [pow_one,P.scale hr]) (P.lift v)
    (fun r hr => by rw [eq,eq,pow_one,P.scale hr])
  rw [eq,lift,Horizontal.lift,Horizontal.lift,P.proj,P.proj] at h
  exact h.symm

variable [IsTopologicalGroup G] [FiniteDimensional ℝ V]

theorem Horizontal.line_leaf (P : Horizontal e D V) (v : V) {g : G}
    (hg : g ∈ P.H (Submodule.span ℝ {v})) : g = P.lift (P.p g) := by
  let line := fun t : ℝ => P.lift (t • v)
  have zero : line 0 = 1 := by simp [line,lift,e.zero]
  have add (r s : ℝ) : line (r+s) = line r * line s := by
    simp only [line,lift,map_smul,e.line]
  let J : Subgroup G := {
    carrier := Set.range line
    one_mem' := ⟨0,zero⟩
    mul_mem' := by rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩; exact ⟨r+s,add r s⟩
    inv_mem' := by
      rintro _ ⟨r,rfl⟩
      exact ⟨-r,eq_inv_of_mul_eq_one_left (by rw [← add,neg_add_cancel,zero])⟩ }
  let E := Submodule.span ℝ {v}
  have sub : Subgroup.closure (P.lines E).generators ≤ J := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (P.mem_generators E).mp hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨t,rfl⟩
  have cl : IsClosed {x | x = P.lift (P.p x)} := isClosed_eq continuous_id
    (e.exp.continuous.comp (P.incl.continuous_of_finiteDimensional.comp P.cont))
  apply closure_minimal _ cl (show g ∈ closure (Subgroup.closure (P.lines E).generators : Set G) from hg)
  intro x hx
  obtain ⟨t,rfl⟩ : ∃ t, line t = x := sub hx
  change P.lift (t • v) = P.lift (P.p (P.lift (t • v)))
  simp only [lift,P.proj]

variable [IsIsometricSMul G G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ] {B : G ≃ G} {K J : ℝ≥0}

theorem unique_lift (T : Triangular e) (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (gen : generates P) (ha : ∀ᵐ x ∂μ, ∃ a, blockAt P B x a)
    (hp : ∀ y, P.p (B y) = P.p y) : ∀ y, B y = y := by
  apply gen.unique one
  intro v x
  let E := Submodule.span ℝ {v}
  have ae : ∀ᵐ g ∂μ, firstOrder (P.lines E) B g := by
    apply ha.mono
    rintro g ⟨a,h⟩
    apply h.firstOrder hf hi
    rw [h.identity hp,Submodule.map_id]
  have mem := along_of_ae T hf ae (P.lift v)
    ((P.mem_generators E).mpr ⟨v,Submodule.subset_span (by simp),rfl⟩) x
  have eq := P.line_leaf v mem
  rw [P.add,P.inv,hp,hp,P.add,neg_add_cancel_left,Horizontal.lift,P.proj] at eq
  exact inv_mul_eq_iff_eq_mul.mp eq

end QINilpotent.PaperII
