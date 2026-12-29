module

public import Fusion.Transport.ContactCone

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace CellTest

open Island

variable {S : Cell} {F G : Flux S} {k θ : ℝ} {v : Flow S}
  {A : HeatLaw S} {C a : ℝ} {f : Marks S} {p : Record S}

def protects (A : HeatLaw S) (F : Flux S) (C : ℝ) : Prop :=
  ∀ (u : Test) (hu : ContDiff ℝ 2 u), (∀ z, A.run u z ≤ 0) →
    ∀ (a : ℝ) (f : Marks S), 0 < a → C ≤ F.score f →
    a • f.exponential ≤ Marks.restrict S hu.continuous → a ≤ A.intake u

theorem contact_axis (hp : protects A F C) (hs : F.movingSteady k θ v)
    {t : ℝ} (h : (t,(0 : Data S)) ∈ contactCone A C hs) : 0 ≤ t := by
  obtain ⟨a,f,ha,hf,hq⟩ := h
  rcases ha.eq_or_lt with he|ha
  · rw [← he,debit_zero,add_zero] at hq
    exact cone_axis hq
  obtain ⟨u,hu,hi,hx,hy,hg⟩ := hq
  have he : a • f.exponential ≤ Marks.restrict S hu.continuous := by
    simp only [debit,Prod.snd_add,zero_add,neg_smul,
      Prod.fst_neg,Prod.snd_neg,neg_apply,neg_le_neg_iff] at hx hy
    exact ⟨⟨fun y => (hx y).1,fun y => (hx y).2⟩,
      ⟨fun x => (hy x).1,fun x => (hy x).2⟩⟩
  have hr : ∀ z, A.run u z ≤ 0 := by
    simpa only [debit,Prod.snd_add,Prod.snd_zero,zero_add,zero_apply] using hg
  have hl := hp u hu hr a f ha hf he
  change A.intake u ≤ t+a at hi
  linarith

theorem contact_gift (hs : F.movingSteady k θ v) (hf : C ≤ F.score f) :
    (-1,(f.exponential,(0 : C(Rect S,ℝ)))) ∈ contactCone A C hs := by
  refine ⟨1,f,zero_le_one,hf,?_⟩
  have ht : (-1,(f.exponential,(0 : C(Rect S,ℝ))))+debit 1 f = 0 := by
    simp [debit]
  rw [ht]
  exact (cone A).zero_mem

theorem mark_shift (f : Marks S) (t : ℝ) :
    (Marks.uniform S t + f).exponential = exp t • f.exponential := by
  ext <;> simp only [Marks.exponential,Marks.uniform,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,ContinuousMap.coe_mk,ContinuousMap.const_apply,add_apply,
    smul_apply,smul_eq_mul,exp_add]

theorem contact_lift (hp : protects A F C) (hs : F.movingSteady k θ v) :
    ∃ G : Flux S, (∀ u : Test, ContDiff ℝ 2 u → Continuous (A.run u) →
      Integrable (A.run u) (G.heat : Measure (Rect S)) ∧
        G.output u = A.intake u + ∫ z, A.run u z ∂(G.heat : Measure (Rect S))) ∧
      ∀ f : Marks S, exp (F.score f-C) ≤ G.score f.exponential := by
  have hi : ∀ {p}, p ∈ cone A → p ∈ contactCone A C hs := fun h => budget_basic hs h
  obtain ⟨L,ht,hm,hl⟩ := larger_prices A (contactCone A C hs) hi (contact_axis hp hs)
  obtain ⟨G,hG⟩ := represent ht hm
  refine ⟨G,A.balance (fun _ h => hl _ (hi h)) hG,fun f => ?_⟩
  have h : C ≤ F.score (Marks.uniform S (C-F.score f)+f) := by
    rw [F.score_add,F.score_const hs,sub_add_cancel]
  have hb := hl _ (contact_gift hs h)
  rw [hG] at hb
  have he : 1 ≤ G.score (Marks.uniform S (C-F.score f)+f).exponential := by
    simp only [price,zero_apply,integral_zero,add_zero] at hb
    rw [Flux.score,Flux.read]
    linarith only [hb]
  rw [mark_shift,G.score_scale,← neg_sub,exp_neg,le_inv_mul_iff₀ (exp_pos _)] at he
  simpa only [mul_one] using he

end CellTest

end Fusion.Transport
