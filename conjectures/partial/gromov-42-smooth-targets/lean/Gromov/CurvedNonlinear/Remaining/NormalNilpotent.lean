module

public import Gromov.CurvedNonlinear.Remaining.MinimalFailure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

variable {P Q : Ideal (Pol n q)}

theorem escaping_normal (hn : 0 < n) (hq : slots n < q) (hb : bad P)
    (hs : ¬Stable (horizontal q) P) :
    ∃ f ∈ P, ∃ F ∈ ann n q, eval (grad (horizontal q) f) F ∉ P := by
  obtain ⟨hp,_,ht⟩ := hb
  let J := Slice.cone (horizontal q) P
  have hi : Coisotropic.Involutive J := fun _ h _ g => Vanishes.bracket h g hp commute
  have hz : nonzero J := by
    unfold Stable at hs
    push Not at hs
    obtain ⟨i,f,hf,hi⟩ := hs
    refine ⟨i,fun h => hi ?_⟩
    have hh : Vanishes (horizontal q) P (X i) := h
    simpa [grad] using hh f hf
  by_contra! h
  have hm : Contains J := fun c d hc f hf => h f hf _ (minor_mem c d hc)
  have he : baseIdeal J = P := projection_cone P
  have hu := Extension.size hn hq
  have hr := restricts_of hn hq hu hp ht hm he.le
  exact unbounded hq hu (Slice.prime _ hp) hi hm hz hr (by rw [he]; exact no_test_bound P ht)

def direct (p : Pol n q →+* K) (f : Pol n q) := fun i => p (horizontal q i f)

omit [CharZero K] in
lemma at_gradient (p : Pol n q →+* K) (f : Pol n q) (F : Symb n q) :
    eval₂Hom p (direct p f) F = p (eval (grad (horizontal q) f) F) := by
  rw [eval,map_eval₂Hom]
  rfl

omit [CharZero K] in
lemma off_cone (hl : Q ≤ RingHom.ker p) (hQ : Q ∈ (I n q).minimalPrimes)
    {f : Pol n q} {F : Symb n q} (hF : F ∈ ann n q)
    (he : eval (grad (horizontal q) f) F ∉ RingHom.ker p)
    {g : Pol n q} (hg : g ∈ Q) (t : K) :
    direct p f ≠ t • direct p g := by
  have hv : ∀ G ∈ ann n q, eval₂Hom p (direct p g) G = 0 := by
    intro G hG
    rw [at_gradient]
    exact hl (conormal_support hQ hG g hg)
  intro h
  apply he
  rw [RingHom.mem_ker,← at_gradient,h]
  exact SymbolPair.scale_ann hv t F hF

open MvPowerSeries

def linearPart (F : coeffRing n K) (i : Fin n) :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (some i) F)

lemma linear_expand (a : Pol n q) : linearPart (expand p a) = direct p a := by
  funext i
  rw [linearPart,expand,Slice.pull,Slice.base_some,Slice.base_const]; rfl

lemma realize_linear (hf : Slice.Fractions p) (hl : Q ≤ RingHom.ker p)
    {F : coeffRing n K} (h : F ∈ Q.map (expand p)) :
    ∃ a ∈ Q, ∃ t : K, t ≠ 0 ∧ direct p a = t • linearPart F := by
  have ht : Q.map (expand p) ≤ RingHom.ker MvPowerSeries.constantCoeff := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap,RingHom.mem_ker,expand,Slice.pull,Slice.base_const]
    exact hl ha
  change F ∈ Ideal.span (expand p '' (Q : Set _)) at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨a,ha,1,one_ne_zero,by rw [one_smul,linear_expand]⟩
  | zero => exact ⟨0,Q.zero_mem,1,one_ne_zero,by ext; simp [direct,linearPart]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,s,hs,ea⟩ := hx
    obtain ⟨b,hb,t,ht',eb⟩ := hy
    obtain ⟨c,d,hc,hd⟩ := hf (t/s)
    refine ⟨d*a+c*b,Q.add_mem (Q.mul_mem_left _ ha) (Q.mul_mem_left _ hb),
      p c*t,mul_ne_zero hc ht',funext fun i => ?_⟩
    have ex : p (horizontal q i a) = s * linearPart x i := congrFun ea i
    have ey : p (horizontal q i b) = t * linearPart y i := congrFun eb i
    simp only [direct,Pi.smul_apply,smul_eq_mul,map_add,Derivation.leibniz,map_mul,
      RingHom.mem_ker.mp (hl ha),RingHom.mem_ker.mp (hl hb),hd,ex,ey,linearPart]
    field_simp
    ring
  | smul a x hx ih =>
    obtain ⟨b,hb,t,ht',eb⟩ := ih
    obtain ⟨c,d,hc,hd⟩ := hf (MvPowerSeries.constantCoeff a)
    refine ⟨d*b,Q.mul_mem_left _ hb,p c*t,mul_ne_zero hc ht',funext fun i => ?_⟩
    have ey : p (horizontal q i b) = t * linearPart x i := congrFun eb i
    have hz : MvPowerSeries.constantCoeff x = 0 := ht hx
    simp only [direct,Pi.smul_apply,smul_eq_mul,map_add,Derivation.leibniz,map_mul,
      RingHom.mem_ker.mp (hl hb),hd,ey,linearPart,hz]
    ring

theorem normal_loss (hn : 0 < n) (hq : slots n < q)
    (h : Minimal bad (RingHom.ker p)) (hf : Slice.Fractions p)
    (hs : ¬Stable (horizontal q) (RingHom.ker p)) :
    ∃ f ∈ RingHom.ker p, ∃ F ∈ ann n q,
      eval₂Hom p (direct p f) F ≠ 0 ∧ direct p f ≠ 0 ∧
      expand p f ∈ ((I n q).map (expand p)).radical ∧
      ∀ Q ∈ (I n q).minimalPrimes, Q ≤ RingHom.ker p →
        ∀ G ∈ Q.map (expand p), linearPart G ≠ direct p f := by
  obtain ⟨f,hf',F,hF,he⟩ := escaping_normal hn hq h.1 hs
  have ha (Q : Ideal (Pol n q)) (hQ : Q ∈ (I n q).minimalPrimes) (hl : Q ≤ RingHom.ker p)
      (G : coeffRing n K) (hg : G ∈ Q.map (expand p)) : linearPart G ≠ direct p f := by
    obtain ⟨a,ha,t,ht,ea⟩ := realize_linear hf hl hg
    intro hz
    exact off_cone hl hQ hF he ha t⁻¹ (by rw [ea,inv_smul_smul₀ ht,hz])
  refine ⟨f,hf',F,hF,by rw [at_gradient]; exact he,?_,?_,ha⟩
  · have : (RingHom.ker p).IsPrime := h.1.1
    obtain ⟨Q,hQ,hl⟩ := Ideal.exists_minimalPrimes_le h.1.2.1
    intro hz
    exact ha Q hQ hl 0 (Ideal.zero_mem _) (by ext; simp [linearPart,hz])
  rw [expand,same_radical h]
  exact Ideal.le_radical (Ideal.mem_map_of_mem _ hf')

theorem normal_nilpotent (hn : 0 < n) (hq : slots n < q)
    (h : Minimal bad (RingHom.ker p)) (hf : Slice.Fractions p)
    (hs : ¬Stable (horizontal q) (RingHom.ker p)) :
    ∃ f ∈ RingHom.ker p, ∃ F ∈ ann n q,
      eval₂Hom p (direct p f) F ≠ 0 ∧ direct p f ≠ 0 ∧
      ∃ k : ℕ, 2 ≤ k ∧ expand p f ^ k ∈ (I n q).map (expand p) ∧
        ∀ Q ∈ (I n q).minimalPrimes, Q ≤ RingHom.ker p → expand p f ∉ Q.map (expand p) := by
  obtain ⟨f,hf',F,hF,he,hz,⟨k,hk⟩,ha⟩ := normal_loss hn hq h hf hs
  have hn' (Q : Ideal (Pol n q)) (hQ : Q ∈ (I n q).minimalPrimes) (hl : Q ≤ RingHom.ker p) :
      expand p f ∉ Q.map (expand p) := fun hm => ha Q hQ hl _ hm (linear_expand f)
  refine ⟨f,hf',F,hF,he,hz,k,?_,hk,hn'⟩
  have : (RingHom.ker p).IsPrime := h.1.1
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_minimalPrimes_le h.1.2.1
  by_contra hk'
  apply hn' Q hQ hl
  apply Ideal.map_mono hQ.1.2
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rw [pow_zero] at hk
    simpa using Ideal.mul_mem_left _ (expand p f) hk
  rwa [pow_one] at hk

end Gromov.CurvedNonlinear.Characteristic
end
