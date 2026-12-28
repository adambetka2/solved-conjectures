module

public import Gromov.CurvedNonlinear.Tools.FrameExtension
public import Gromov.CurvedNonlinear.Tools.ResidueFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {n q d : ℕ} {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K} {V : ValuationSubring K}
    {R : RowFrame p E W d}

lemma frame_transport (R : RowFrame p E W d) (hw : equations row ≤ W) (a : Fin d) :
    transport p 1 0 (fun s => R.term (s,[]) a) (fun i s => R.term (s,[i]) a) := by
  intro k
  have he := congrFun (R.zero _ (hw (system.row k))) a
  simp only [map_add,map_sum,R.scale,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Stack.zeroth,Pi.zero_apply] at he
  simp only [one_mul,Pi.zero_apply,zero_mul,zero_add]
  exact he

variable {h : controlledD E V} (G : Reduction h F)
    {ρ : Pol n q →+* V}

lemma reduced_normal (B : Balance R V) (hw : equations row ≤ W)
    (hp : V.toSubring.subtype.comp ρ = p) {c : Fin q → Pol n q}
    (hc : ∀ j, (∑ k, c k * U k j) = 0) (a : Fin d) :
    ∑ k, (G.π.comp ρ) (c k) * second (G.π.comp ρ) (fun s => G.Z B (s,[]) a) k = 0 := by
  have he : ∑ k, ρ (c k) * second ρ (fun s => B.col h (s,[]) a) k = 0 := by
    apply V.toSubring.subtype_injective
    have hh (x) : V.toSubring.subtype (ρ x) = p x := DFunLike.congr_fun hp x
    have hz (s) : V.toSubring.subtype (B.col h (s,[]) a) = R.term (s,[]) a := by
      change B.t ^ (0:ℕ) * R.term (s,[]) a = _
      rw [pow_zero,one_mul]
    simp only [second,map_sum,map_mul,map_zero,hh,hz]
    exact normal_transport (frame_transport R hw a) (fun _ _ h' => by simpa using h') hc
  simpa only [map_sum,map_mul,map_zero,second,RingHom.comp_apply,Reduction.Z,
    Function.comp_apply] using congrArg G.π he

lemma reduced_first (B : Balance R V) (hw : equations row ≤ W)
    (hp : V.toSubring.subtype.comp ρ = p) (hs : V.valuation B.t < 1) (k : Fin q) (a : Fin d) :
    ∑ i, ∑ j, (G.π.comp ρ) (U k j) * G.Z B (Sym2.mk i j,[i]) a = 0 := by
  have he : B.factor * second ρ (fun s => B.col h (s,[]) a) k +
      ∑ i, ∑ j, ρ (U k j) * B.col h (Sym2.mk i j,[i]) a = 0 := by
    apply V.toSubring.subtype_injective
    have hh (x) : V.toSubring.subtype (ρ x) = p x := DFunLike.congr_fun hp x
    have hz (s) : V.toSubring.subtype (B.col h (s,[]) a) = R.term (s,[]) a := by
      change B.t ^ (0:ℕ) * R.term (s,[]) a = _
      rw [pow_zero,one_mul]
    have hi (s i) : V.toSubring.subtype (B.col h (s,[i]) a) = B.t * R.term (s,[i]) a := by
      change B.t ^ (1:ℕ) * R.term (s,[i]) a = _
      rw [pow_one]
    have hf := frame_transport R hw a k
    simp only [one_mul,Pi.zero_apply,zero_mul,zero_add,second] at hf
    simp only [second,map_add,map_sum,map_mul,map_zero,hh,hz,hi,mul_left_comm _ B.t,
      ← Finset.mul_sum]
    change B.t * _ + B.t * _ = 0
    rw [← mul_add,hf,mul_zero]
  have ht : G.π B.factor = 0 := (G.zero _).mpr hs
  simpa only [map_add,map_mul,map_sum,map_zero,ht,zero_mul,zero_add,RingHom.comp_apply,
    Reduction.Z,Function.comp_apply] using congrArg G.π he

theorem eigen_polarization (B : Balance R V) (hw : equations row ≤ W)
    (hp : V.toSubring.subtype.comp ρ = p) (hs : V.valuation B.t < 1)
    {v : Column d F} {ξ : Fin n → F} (hv : v ≠ 0)
    (he : ∀ i, v ᵥ* G.C B i = ξ i • v) :
    polarization (G.π.comp ρ) ξ (fun s => v ⬝ᵥ G.Z B (s,[])) := by
  let u := G.π.comp ρ
  refine ⟨initial_nonzero (G.step B hs) (fun j => ⟨_,G.axes B j⟩) hv he,fun c hc => ?_,fun k => ?_⟩
  · have hh : ∑ k, u (c k) • (∑ i, ∑ j, u (H k i j) • G.Z B (Sym2.mk i j,[])) = 0 := by
      ext a
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      exact reduced_normal G B hw hp hc a
    have hg := congrArg (v ⬝ᵥ ·) hh
    simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] at hg
    exact hg
  have hh : ∑ i, ∑ j, u (U k j) • G.Z B (Sym2.mk i j,[i]) = 0 := by
    ext a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact reduced_first G B hw hp hs k a
  have hg := congrArg (v ⬝ᵥ ·) hh
  simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] at hg
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hg
  rw [first,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : G.Z B (Sym2.mk i j,[i]) = G.C B i *ᵥ G.Z B (Sym2.mk i j,[]) :=
    G.step B hs i (Sym2.mk i j,[])
  rw [hi,dotProduct_mulVec,he,smul_dotProduct,smul_eq_mul,mul_left_comm]

theorem eigen_exclusion [IsAlgClosed F] (hn : 0 < n) (hq : slots n < q)
    {P : Ideal (Pol n q)} (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    (B : Balance R V) (hw : equations row ≤ W) (hc : Commutes E)
    (hd : ∀ i x, E i (p x) = p (horizontal q i x))
    (hr : V.toSubring.subtype.comp ρ = p)
    (hl : RingHom.ker (G.π.comp ρ) ≤ P) (hs : V.valuation B.t < 1) : False := by
  obtain ⟨v,ξ,hv,hz,he,hf⟩ := G.eigen B hc hs
  have hm := characteristic_ray (eigen_polarization G B hw hr hs hv he)
  have heq (x) : (ρ x : K) = p x := DFunLike.congr_fun hr x
  have hh (i x) : G.δ i ((G.π.comp ρ) x) = (G.π.comp ρ) (horizontal q i x) := by
    rw [RingHom.comp_apply,G.diff,RingHom.comp_apply]
    apply congrArg G.π
    apply Subtype.ext
    change E i (ρ x) = _
    rw [heq,hd,heq]
  have hi : Coisotropic.Involutive (rayIdeal (G.π.comp ρ) ξ) :=
    fun _ a _ b => ray_bracket (frobenius_integrable hh hf) a b
  exact no_cone_below hn hq hp ht (ray_prime _ _) hi hm hl hz
    (fun t _ h' => ray_mem.mp h' t)

theorem no_closed_frame [IsAlgClosed K] (hn : 0 < n) (hq : slots n < q)
    {P J : Ideal (Pol n q)} (hp : P.IsPrime) (ht : ¬Ambient.Tests P)
    (hw : Maximal (admissible P) W)
    (hj : Stable (horizontal q) J) (hl : (scalars W).radical < J) (hle : J ≤ P)
    (hu : hasCenter p V J) (hc : Commutes E)
    (hd : ∀ i x, E i (p x) = p (horizontal q i x))
    (he : controlledD E V) (hdim : 0 < d) (R : RowFrame p E W d) : False := by
  let ρ := p.codRestrict V.toSubring hu.1
  obtain ⟨L,hL,hC,hA,⟨G⟩⟩ := reduction_exists he ρ
  have hb : RingHom.ker (G.π.comp ρ) ≤ P := by
    intro x hx
    exact hle ((hu.2 _).mpr ((G.zero _).mp hx))
  obtain ⟨S,⟨B⟩⟩ := balanced_frame R V
  exact eigen_exclusion G hn hq hp ht B hw.1.2.1 hc hd rfl hb
    (B.small he hdim hw hj hl hle hu)

theorem no_bad_prime (hn : 0 < n) (hq : slots n < q)
    {P : Ideal (Pol n q)} (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hi : I n q ≤ P) : False := by
  obtain ⟨W,hw⟩ := maximal_system hi
  obtain ⟨J,L,hL,hC,u,T,U,m,hj,hl,hle,_,_,hu,hc,hd,hv,hm,⟨B⟩⟩ :=
    stationary_frame hn hq hp ht hw
  obtain ⟨F,hF,hF',hA,v,D,Z,hu',hc',hd',hv',⟨S⟩⟩ := closed_frame hu hc hd hv B
  exact no_closed_frame hn hq hp ht hw hj hl hle hu' hc' hd' hv' hm S

end Gromov.CurvedNonlinear.Characteristic.Simple
end
