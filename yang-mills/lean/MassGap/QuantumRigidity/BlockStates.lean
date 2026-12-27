module

public import MassGap.QuantumRigidity.PacketModes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.VolumeGap YMMassGap.QuantumRigidity.SU2ElectricPacket
open scoped Classical

namespace YMMassGap.VacuumBlock

variable {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (v : VertexRect a b c)

def corner : Pairs (EdgeRect a b c) 1 where
  first _ := (v,0)
  second _ := (stepVertexRect v 0,1)
  inj₁ := Function.injective_of_subsingleton _
  inj₂ := Function.injective_of_subsingleton _
  sep _ _ := by simp

private theorem vac_invariant (β : ℝ) (g : GaugeRect a b c) (x : SpaceRect a b c) :
    wilsonVacFn a b c β (gaugeAct g x) = wilsonVacFn a b c β x := by
  apply mul_left_cancel₀ (wilsonTopEig_pos a b c β).ne'
  rw [← wilsonVacFn_eig,← wilsonVacFn_eig]
  simp_rw [wilsonKernel_gauge_left]

private theorem physical {ψ : SpaceRect a b c → ℝ} (hp : Continuous ψ)
    (inv : ∀ g x, ψ (gaugeAct g x) = ψ x) : toLpCont ψ hp ∈ physSpace a b c := by
  intro g
  rw [gaugeUnitary,compMeasurePreserving_toLpCont (continuous_gaugeAct_fixed a b c g)
    (measurePreserving_gaugeAct a b c g)]
  exact toLpCont_congr _ _ (inv g)

private def loop (d : Fin 3) (x : SpaceRect a b c) := SU2.normTrace (spPlaqHol x v 0 d)

private theorem loop_cont (d : Fin 3) : Continuous (loop v d) :=
  SU2.continuous_normTrace.comp (continuous_spPlaqHol v 0 d)

private theorem loop_inv (d : Fin 3) (g : GaugeRect a b c) (x : SpaceRect a b c) :
    loop v d (gaugeAct g x) = loop v d x := by
  rw [loop,spPlaqHol_gaugeAct,SU2.normTrace_conj]
  rfl

private theorem loop_eval (d : Fin 3) (h : d ≠ 0) (hne : v ≠ stepVertexRect v d) (a₀ : SU2) :
    ∃ x, loop v d x = SU2.normTrace a₀ := by
  refine ⟨fun e => if e = (v,0) then a₀ else 1, ?_⟩
  simp [loop,spPlaqHol,h,hne.symm]

private theorem fixed {e : EdgeRect a b c} (h : e ≠ (v,0))
    (h' : e ≠ (stepVertexRect v 0,1)) (u : Fin 1 → SU2) (x : SpaceRect a b c) :
    rotate (corner v) u x e = x e := by
  simp [rotate,shift,corner,Ne.symm h,Ne.symm h']

private theorem rotated (hc : 2 ≤ c) (x : SpaceRect a b c) :
    ∃ y : SU2, ∀ u, loop v 2 (rotate (corner v) u x) = SU2.normTrace (u 0 * y) := by
  let z := x (stepVertexRect v 0,2) * (x (stepVertexRect v 2,0))⁻¹ * (x (v,2))⁻¹
  refine ⟨z * x (v,0), fun u => ?_⟩
  have hn : stepVertexRect v 2 ≠ v :=
    fun h => finSuccMod_ne_self hc v.2.2 (congrArg (fun w : VertexRect a b c => w.2.2) h)
  have he : rotate (corner v) u x (v,0) = x (v,0) * u 0 := by
    have e : shift (corner v).first u (v,0) = u 0 := by
      unfold shift
      rw [dite_eq_left (show ∃ i, (corner v).first i = (v,0) from ⟨0,rfl⟩)]
      exact congrArg u (Subsingleton.elim _ _)
    simp [rotate,e,show shift (corner v).second u (v,0) = 1 by simp [shift,corner]]
  rw [loop,spPlaqHol,he, fixed v (by simp) (by simp) u x,
    fixed v (by simp [hn]) (by simp) u x, fixed v (by simp) (by simp) u x]
  rw [← mul_assoc,SU2.normTrace_mul_comm _ (x (v,0))]
  simp [z,mul_assoc]

theorem physical_discarded (hc : 2 ≤ c) (β : ℝ) (m : ℕ) :
    ∃ (ψ : SpaceRect a b c → ℝ) (hp : Continuous ψ),
      toLpCont ψ hp ∈ physSpace a b c ∧
      toLpCont (μ := spaceHaar a b c) ψ hp ≠ 0 ∧ Discarded (corner v) m β ψ := by

  obtain ⟨F,cf,⟨h,hh⟩,null⟩ := packet_null m
  let Ω := wilsonVacFn a b c β
  let ψ := fun x => F (loop v 2 x) / Ω x
  have H := ground a b c β
  have hp : Continuous ψ := (cf.comp (loop_cont v 2)).div H.vac (fun x => (H.pos x).ne')
  refine ⟨ψ,hp,physical hp ?_,?_,?_⟩
  · intro g x
    simp only [ψ,Ω,loop_inv,vac_invariant]
  · have hn : v ≠ stepVertexRect v 2 :=
      fun h => finSuccMod_ne_self hc v.2.2 (congrArg (fun w : VertexRect a b c => w.2.2) h.symm)
    obtain ⟨x,hx⟩ := loop_eval v 2 (by decide) hn h
    intro hz
    have e := continuous_eq_zero_of_toLpCont_eq_zero hp hz x
    unfold ψ at e
    rw [hx] at e
    exact (div_ne_zero hh (H.pos x).ne') e
  · intro x
    obtain ⟨y,hy⟩ := rotated v hc x
    have e (z : SpaceRect a b c) : Ω z * ψ z = F (loop v 2 z) :=
      mul_div_cancel₀ _ (H.pos z).ne'
    have hw (u : Fin 1 → SU2) : weight m u = packet m (u 0)^2 := by simp [weight]
    change avg (piHaar (Fin 1)) (rotate (corner v)) (weight m) (fun z => Ω z * ψ z) x = 0
    unfold avg
    simp_rw [e,hy,hw]
    have hi : Continuous (fun t => packet m t ^ 2 * F (SU2.normTrace (t*y))) :=
      ((packet_continuous m).pow 2).mul (cf.comp (SU2.continuous_normTrace.comp
        (continuous_id.mul continuous_const)))
    exact (integral_comp_eval (μ := fun _ : Fin 1 => su2Haar) (i := 0)
      hi.aestronglyMeasurable).trans (null y)

theorem physical_retained (ha : 2 ≤ a) (hb : 2 ≤ b) (β : ℝ) :
    ∃ (ψ : SpaceRect a b c → ℝ) (hp : Continuous ψ),
      toLpCont ψ hp ∈ physSpace a b c ∧
      toLpCont (μ := spaceHaar a b c) ψ hp ≠ 0 ∧
      inner ℝ (wilsonVac a b c β) (toLpCont ψ hp) = 0 ∧ ∀ m, loss (corner v) m β ψ = 0 := by
  let Ω := wilsonVacFn a b c β
  let F := loop v 1
  let M := ∫ x, Ω x ^ 2 * F x ∂spaceHaar a b c
  let ψ := fun x => Ω x * (F x - M)
  have H := ground a b c β
  have hp : Continuous ψ := H.vac.mul ((loop_cont v 1).sub continuous_const)
  refine ⟨ψ,hp,physical hp ?_,?_,?_,?_⟩
  · intro g x
    simp only [ψ,Ω,F,loop_inv,vac_invariant]
  · have hn : v ≠ stepVertexRect v 1 :=
      fun h => finSuccMod_ne_self hb v.2.1 (congrArg (fun w : VertexRect a b c => w.2.1) h.symm)
    intro hz
    have e (u : SU2) : SU2.normTrace u = M := by
      obtain ⟨x,hx⟩ := loop_eval v 1 (by decide) hn u
      have h := continuous_eq_zero_of_toLpCont_eq_zero hp hz x
      exact hx.symm.trans (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (H.pos x).ne'))
    have e₁ : (1:ℝ) = M := e 1
    have e₂ : (-1:ℝ) = M := e SU2.negOne
    linarith
  · rw [wilsonVac,inner_toLpCont_toLpCont]
    have n : (∫ x, Ω x ^ 2 ∂spaceHaar a b c) = 1 := by
      rw [← norm_sq_toLpCont Ω H.vac]
      exact (congrArg (fun z : ℝ => z^2) (wilsonVac_norm a b c β)).trans (one_pow _)
    have h (x : SpaceRect a b c) : wilsonVacFn a b c β x * ψ x = Ω x ^ 2 * F x - Ω x ^ 2 * M := by
      change Ω x * (Ω x * (F x - M)) = _
      ring
    simp_rw [h]
    rw [integral_sub (ci (by exact (H.vac.pow 2).mul (loop_cont v 1)))
      (ci (by exact (H.vac.pow 2).mul continuous_const)),integral_mul_const,n,one_mul]
    exact sub_self M
  · intro m
    have h (u : Fin 1 → SU2) (x : SpaceRect a b c) : F (rotate (corner v) u x) = F x := by
      have hn : v ≠ stepVertexRect v 1 :=
        fun h => finSuccMod_ne_self hb v.2.1 (congrArg (fun w : VertexRect a b c => w.2.1) h.symm)
      have hn' : v ≠ stepVertexRect v 0 :=
        fun h => finSuccMod_ne_self ha v.1 (congrArg (fun w : VertexRect a b c => w.1) h.symm)
      have e : rotate (corner v) u x (v,0) * rotate (corner v) u x (stepVertexRect v 0,1) =
          x (v,0) * x (stepVertexRect v 0,1) := path_product (corner v) u x 0
      unfold F loop spPlaqHol
      rw [e,fixed v (e := (stepVertexRect v 1,0)) (by simp [hn.symm]) (by simp) u x,
        fixed v (e := (v,1)) (by simp) (by simp [hn']) u x]
    exact retained H (rotate_sampling (corner v) m) (f := fun z => F z - M)
      (fun u x => congrArg (· - M) (h u x))

end YMMassGap.VacuumBlock
