module

public import Gromov.CurvedNonlinear.AllDimensions
public import Gromov.CurvedNonlinear.StatementAudit

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets CurvedNonlinearAudit

namespace Gromov.Curved

variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]

abbrev SmoothMaps (n q : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] :=
  ContMDiffMap 𝓘(ℝ, R n) 𝓘(ℝ, R q) M N ∞

def chartWindows (n q : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N] : Set (Set (SmoothMaps n q M N)) :=
  {S | ∃ (f : SmoothMaps n q M N) (w : Window n q f), S = {g : SmoothMaps n q M N | Close w g}}

@[instance_reducible] def strongWhitney (n q : ℕ) (M N : Type)
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (R n) M] [ChartedSpace (R q) N] :
    TopologicalSpace (SmoothMaps n q M N) :=
  TopologicalSpace.generateFrom (chartWindows n q M N)

def DerivativeInversion (h : Tensors q N) (U : Set (SmoothMaps n q M N)) : Prop :=
  ∃ (a b : ℕ) (Ω : Chart n M → Chart q N → Set (Inputs n q a))
    (r : Chart n M → Chart q N → Rule n q a b),
    (∀ c d, IsOpen (Ω c d) ∧ ContDiffOn ℝ ∞ (r c d) (Ω c d)) ∧
    (∀ f ∈ U, ∀ c d, ∀ x ∈ domain f c d, (x,jet a (inCharts f c d) x) ∈ Ω c d) ∧
    ∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
      ∃ V : Chart q N → M → R q, Along f V n ∧
        ∀ c d, ∀ x ∈ domain f c d,
          (∀ i j, HasDerivAt (fun t : ℝ =>
            induced (h d) (inCharts f c d + t • (V d ∘ c.val.symm)) x i j) (g c x i j) 0) ∧
          V d (c.val.symm x) = r c d (x,jet a (inCharts f c d) x) (jet b (g c) x)

def Whitney42 : Prop :=
  ∀ (n q : ℕ), slots n < q →
  ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h →
      letI := strongWhitney n q M N
      ∃ U : Set (SmoothMaps n q M N), IsOpen U ∧ Dense U ∧ DerivativeInversion h U

local instance : TopologicalSpace (SmoothMaps n q M N) := strongWhitney n q M N

variable [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]

theorem window_basis [Nonempty M] [T2Space M] [SecondCountableTopology M]
    {S : Set (SmoothMaps n q M N)} (hS : IsOpen S) (f : SmoothMaps n q M N) (hf : f ∈ S) :
    ∃ w : Window n q f, ∀ g : SmoothMaps n q M N, Close w g → g ∈ S := by
  change TopologicalSpace.GenerateOpen (chartWindows n q M N) S at hS
  induction hS with
  | basic S h =>
    obtain ⟨g,w,rfl⟩ := h
    obtain ⟨v,hv⟩ := curved_recenter (smooth_iff_contMDiff.mpr g.contMDiff)
      (smooth_iff_contMDiff.mpr f.contMDiff) w hf
    exact ⟨v,fun _ h => hv _ h⟩
  | univ =>
    obtain ⟨w,_⟩ := trivial_curved_window (n := n) (q := q) ⟨f,f.contMDiff⟩
    exact ⟨w,fun _ _ => mem_univ _⟩
  | inter _ _ _ _ ih jh =>
    obtain ⟨v,hv⟩ := ih hf.1
    obtain ⟨w,hw⟩ := jh hf.2
    obtain ⟨u,hu⟩ := curved_refine_pair v w
    exact ⟨u,fun g hg => ⟨hv g (hu _ hg).1,hw g (hu _ hg).2⟩⟩
  | sUnion _ _ ih =>
    obtain ⟨T,ht,hf⟩ := hf
    obtain ⟨w,hw⟩ := ih T ht hf
    exact ⟨w,fun g hg => mem_sUnion_of_mem (hw g hg) ht⟩

theorem generic_whitney [Nonempty M] [T2Space M] [SecondCountableTopology M]
    {U : Set (M → N)} (hu : Generic n q U) :
    IsOpen {f : SmoothMaps n q M N | ⇑f ∈ U} ∧ Dense {f : SmoothMaps n q M N | ⇑f ∈ U} := by
  constructor
  · apply isOpen_iff_forall_mem_open.mpr
    intro f hf
    obtain ⟨w,hw⟩ := hu.2.1 _ hf
    refine ⟨{g : SmoothMaps n q M N | Close w g},
      fun g hg => hw _ (smooth_iff_contMDiff.mpr g.contMDiff) hg,?_,curved_close_self w⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem (g := chartWindows n q M N) ⟨f,w,rfl⟩
  · apply dense_iff_inter_open.mpr
    rintro S hS ⟨f,hf⟩
    obtain ⟨w,hw⟩ := window_basis hS f hf
    obtain ⟨g,hg,hc⟩ := hu.2.2 _ (smooth_iff_contMDiff.mpr f.contMDiff) w
    let G : SmoothMaps n q M N := ⟨g,smooth_iff_contMDiff.mp (hu.1 g hg)⟩
    exact ⟨G,hw G hc,hg⟩

theorem inverts_derivative {h : Tensors q N} (hh : SmoothTensor h)
    {U : Set (M → N)} (hi : Inverts n h U) :
    DerivativeInversion h {f : SmoothMaps n q M N | ⇑f ∈ U} := by
  obtain ⟨a,b,Ω,r,hr,ho,hv⟩ := hi
  refine ⟨a,b,Ω,r,hr,fun f hf => ho f hf,?_⟩
  intro f hf g hg
  obtain ⟨V,hV,he⟩ := hv _ hf g hg
  refine ⟨V,hV,fun c d x hx => ⟨?_,(he c d x hx).2⟩⟩
  intro i j
  rw [← (he c d x hx).1]
  have hF := smooth_iff_contMDiff.mpr f.contMDiff
  have ha := (domain_isOpen hF.1 c d).mem_nhds hx
  have hb : inCharts f c d x ∈ d.val.target := d.val.map_source hx.2
  exact curved_first_variation
    (((hh.1 d).contDiffAt (d.val.open_target.mem_nhds hb)).differentiableAt (by simp))
    (((hF.2 c d).contDiffAt ha).differentiableAt (by simp))
    (((hV.1 c d).contDiffAt ha).differentiableAt (by simp)) i j

theorem whitney_inversion : Whitney42 := by
  intro n q hq M N _ _ _ _ _ _ _ _ _ _ h hh
  by_cases ne : Nonempty M ∧ Nonempty N
  · obtain ⟨hm,hn⟩ := ne
    obtain ⟨U,hu,hi⟩ := infinitesimal_inversion hq M N h hh
    exact ⟨_,(generic_whitney hu).1,(generic_whitney hu).2,inverts_derivative hh.1 hi⟩
  refine ⟨univ,isOpen_univ,dense_univ,0,0,fun _ _ => univ,fun _ _ _ => 0,
    fun _ _ => ⟨isOpen_univ,contDiffOn_const⟩,fun _ _ _ _ _ _ => mem_univ _,?_⟩
  intro f _ g _
  refine ⟨fun _ _ => 0,⟨fun _ _ => contDiffOn_const,fun _ _ _ _ _ => (map_zero _).symm⟩,?_⟩
  intro c d x _
  exact (ne ⟨⟨c.val.symm x⟩,⟨f (c.val.symm x)⟩⟩).elim

end Gromov.Curved
end
