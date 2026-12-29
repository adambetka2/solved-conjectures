module

public import Fusion.Transport.ContactMarks
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace CellTest

open Island

variable {S : Cell} {F : Flux S} {k θ : ℝ} {v : Flow S}
  {A : HeatLaw S} {C a b : ℝ} {f g : Marks S} {p q : Record S}

def debit (a : ℝ) (f : Marks S) : Record S := (a,((-a) • f.exponential,0))

theorem debit_zero (f : Marks S) : debit 0 f = 0 := by
  simp [debit]

theorem debit_scale (c a : ℝ) (f : Marks S) : c • debit a f = debit (c*a) f := by
  simp only [debit,Prod.smul_mk,smul_eq_mul,smul_smul,mul_neg,smul_zero]

theorem debit_mix (f g : Marks S) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) :
    debit a f+debit b g ≤
      debit (a+b) ((a/(a+b)) • f+(b/(a+b)) • g) := by
  have he (x y : ℝ) :
      -a*exp x+ -b*exp y ≤ -(a+b)*exp (a/(a+b)*x+b/(a+b)*y) := by
    have h₁ := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) (div_nonneg ha h.le)
      (div_nonneg hb h.le) (by rw [← add_div,div_self h.ne'])
    simp only [smul_eq_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ h.le
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ h.ne',← mul_assoc,mul_div_cancel₀ _ h.ne'] at h₂
    linarith
  exact ⟨le_rfl,⟨⟨⟨fun y => he _ _,fun y => he _ _⟩,
    ⟨fun x => he _ _,fun x => he _ _⟩⟩, (zero_add _).le⟩⟩

theorem cone_incr {r : Record S} (hp : r+p ∈ cone A) (he : p ≤ q) :
    r+q ∈ cone A := by
  obtain ⟨u,hu,hi,hx,hy,hg⟩ := hp
  exact ⟨u,hu,hi.trans (add_le_add le_rfl he.1),
    fun y => ⟨(hx y).1.trans (add_le_add le_rfl (he.2.1.1.1 y)),
      (hx y).2.trans (add_le_add le_rfl (he.2.1.1.2 y))⟩,
    fun x => ⟨(hy x).1.trans (add_le_add le_rfl (he.2.1.2.1 x)),
      (hy x).2.trans (add_le_add le_rfl (he.2.1.2.2 x))⟩,
    fun z => (hg z).trans (add_le_add le_rfl (he.2.2 z))⟩

def budget (A : HeatLaw S) (F : Flux S) (C : ℝ) (p : Record S) : Prop :=
  ∃ (a : ℝ) (f : Marks S), 0 ≤ a ∧ C ≤ F.score f ∧ p+debit a f ∈ cone A

theorem budget_basic (hs : F.movingSteady k θ v) (hp : p ∈ cone A) :
    budget A F C p :=
  ⟨0, Marks.uniform S C,le_rfl,(F.score_const hs C).ge, by rwa [debit_zero,add_zero]⟩

theorem budget_add (hp : budget A F C p) (hq : budget A F C q) :
    budget A F C (p+q) := by
  obtain ⟨a,f,ha,hf,hp⟩ := hp
  obtain ⟨b,g,hb,hg,hq⟩ := hq
  have ht := (cone A).add_mem hp hq
  rw [add_add_add_comm] at ht
  rcases (add_nonneg ha hb).eq_or_lt with he|h
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    rw [h₁,h₂,debit_zero,zero_add] at ht
    exact ⟨0,g,le_rfl,hg,ht⟩
  refine ⟨a+b,(a/(a+b)) • f+(b/(a+b)) • g,h.le,?_,
    cone_incr ht (debit_mix f g ha hb h)⟩
  rw [F.score_add,F.score_scale,F.score_scale]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hf (div_nonneg ha h.le))
    (mul_le_mul_of_nonneg_left hg (div_nonneg hb h.le)))
  rw [← add_mul,← add_div,div_self h.ne',one_mul]

theorem budget_scale (hp : budget A F C p) {c : ℝ} (hc : 0 ≤ c) :
    budget A F C (c • p) := by
  obtain ⟨a,f,ha,hf,hp⟩ := hp
  refine ⟨c*a,f,mul_nonneg hc ha,hf,?_⟩
  rw [← debit_scale,← smul_add]
  exact (cone A).smul_mem hc hp

def contactCone (A : HeatLaw S) (C : ℝ) (hs : F.movingSteady k θ v) :
    PointedCone ℝ (Record S) where
  carrier := {p | budget A F C p}
  zero_mem' := budget_basic hs (cone A).zero_mem
  add_mem' := fun hp hq => budget_add hp hq
  smul_mem' := fun c _ hp => budget_scale hp c.val_nonneg

end CellTest

end Fusion.Transport
