module

public import MassGap.QuantumRigidity.GaugeHamiltonian

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators ENNReal
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n r k v : ℕ} [Fact (2 ≤ N)]

def vacuumConstant (N n : ℕ) : WaveHilbert N (n+1) :=
  waveLp (restConst 1)

theorem vacuumConstant_fixed {M : LocalModel N n r k} (L : PlaquetteGeometry M v) (g : Fin v → SUN N) :
    gaugeWave L g (vacuumConstant N n) = vacuumConstant N n := by
  unfold gaugeWave vacuumConstant waveLp
  rw [waveTransform_core]
  congr 1

theorem positive_overlap (x : WaveHilbert N (n+1)) (hx : ‖x‖ = 1)
    (hp : ∀ᵐ u ∂restHaar N (n+1), 0 ≤ x u) : 0 < inner ℝ x (vacuumConstant N n) := by
  rw [MeasureTheory.L2.inner_def]
  have h := (coreMap (restConst (N := N) (n := n+1) 1)).coeFn_toLp (p := 2) (𝕜 := ℝ) (restHaar N (n+1))
  have heq : (∫ u, inner ℝ (x u) ((vacuumConstant N n) u) ∂restHaar N (n+1)) =
      ∫ u, x u ∂restHaar N (n+1) := by
    apply integral_congr_ae
    filter_upwards [h] with u hu
    change inner ℝ (x u) ((ContinuousMap.toLp 2 (restHaar N (n+1)) ℝ (coreMap (restConst 1))) u) = _
    rw [hu]
    rw [Real.inner_apply]
    change x u*1 = x u
    ring
  rw [heq]
  have hi : Integrable (fun u => x u) (restHaar N (n+1)) := (Lp.memLp x).integrable (by norm_num)
  have hn := integral_nonneg_of_ae hp
  apply lt_of_le_of_ne hn
  intro hz
  have ha := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp hz.symm
  have hx0 : x = 0 := Lp.ext (ha.trans (Lp.coeFn_zero ℝ 2 (restHaar N (n+1))).symm)
  rw [hx0,norm_zero] at hx
  norm_num at hx

def groundSector (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :=
  EigenSector (fullShiftResolvent M κ J hκ) ‖fullShiftResolvent M κ J hκ‖

instance groundSector_complete (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    CompleteSpace (groundSector M κ J hκ) := eigensector_complete _ _

theorem groundEigen_mem_sector (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J)
    (x : (fullHamiltonian M κ J hκ).domain)
    (he : fullHamiltonian M κ J hκ x = fullBottom M κ J • x.val) :
    x.val ∈ groundSector M κ J hκ := by
  let R := fullShiftResolvent M κ J hκ
  let ell := ‖R‖
  have hell : 0 < ell := norm_pos_iff.mpr (fullShiftResolvent_ne_zero M κ J hκ)
  obtain ⟨z,hz⟩ := x.property
  have hx : x = Harg M κ J hκ z := Subtype.ext hz.symm
  rw [hx] at he ⊢
  change inverseShift R (fullShiftResolvent_inj M κ J hκ) κ (inverseShift_arg _ _ _ z) =
    fullBottom M κ J • R z at he
  rw [inverseShift_apply,← groundEnergy_eq_fullBottom M κ J hκ hJ] at he
  change z-κ • R z = (ell⁻¹-κ) • R z at he
  rw [sub_smul] at he
  have he' := congrArg (fun w : WaveHilbert N (n+1) => w+κ • R z) he
  simp only [sub_add_cancel] at he'
  change R z ∈ EigenSector R ell
  rw [Module.End.mem_eigenspace_iff]
  change R (R z) = ell • R z
  have hh := congrArg R he'
  change R z = R (ell⁻¹ • R z) at hh
  rw [map_smul] at hh
  have hmul := congrArg (fun a : WaveHilbert N (n+1) => ell • a) hh
  change ell • R z = ell • (ell⁻¹ • R (R z)) at hmul
  rw [smul_smul,mul_inv_cancel₀ hell.ne',one_smul] at hmul
  exact hmul.symm

theorem groundSector_gauge (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (g : Fin v → SUN N)
    (x : groundSector M κ J hκ) :
    gaugeWave L g x.val ∈ groundSector M κ J hκ := by
  have hx : fullShiftResolvent M κ J hκ x.val = ‖fullShiftResolvent M κ J hκ‖ • x.val :=
    Module.End.mem_eigenspace_iff.mp x.property
  change gaugeWave L g x.val ∈ EigenSector (fullShiftResolvent M κ J hκ) ‖fullShiftResolvent M κ J hκ‖
  apply Module.End.mem_eigenspace_iff.mpr
  change fullShiftResolvent M κ J hκ (gaugeWave L g x.val) =
    ‖fullShiftResolvent M κ J hκ‖ • gaugeWave L g x.val
  rw [gauge_resolvent M L κ J hκ hJ g,hx,map_smul]

def groundProjection (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    groundSector M κ J hκ :=
  (groundSector M κ J hκ).orthogonalProjectionOnto (vacuumConstant N n)

theorem groundProjection_nonzero (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    groundProjection M κ J hκ ≠ 0 := by
  obtain ⟨x,hx,hE,hp⟩ := exists_nonnegative_ground_eigen M κ J hκ hJ
  let y : groundSector M κ J hκ := ⟨x.val,groundEigen_mem_sector M κ J hκ hJ x hE⟩
  have hh : 0 < inner ℝ y.val (vacuumConstant N n) := positive_overlap x.val hx hp
  intro hzero
  have hi := (groundSector M κ J hκ).inner_orthogonalProjectionOnto_eq_of_mem_left y (vacuumConstant N n)
  change inner ℝ y (groundProjection M κ J hκ) = inner ℝ y.val (vacuumConstant N n) at hi
  rw [hzero,inner_zero_right] at hi
  linarith

theorem groundProjection_fixed (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) (g : Fin v → SUN N) :
    gaugeWave L g (groundProjection M κ J hκ).val = (groundProjection M κ J hκ).val := by
  let P := groundSector M κ J hκ
  let p := groundProjection M κ J hκ
  let t : P := ⟨gaugeWave L g p.val,groundSector_gauge M L κ J hκ hJ g p⟩
  have he : t = p := by
    apply ext_inner_left ℝ
    intro w
    let w0 : P := ⟨gaugeWave L g⁻¹ w.val,groundSector_gauge M L κ J hκ hJ g⁻¹ w⟩
    have hw : gaugeWave L g w0.val = w.val := by
      have hh := gaugeWave_inverse L g⁻¹ w.val
      simpa only [inv_inv,w0] using hh
    calc
      inner ℝ w t = inner ℝ w.val (gaugeWave L g p.val) := rfl
      _ = inner ℝ (gaugeWave L g w0.val) (gaugeWave L g p.val) := by rw [hw]
      _ = inner ℝ w0.val p.val := (gaugeWave L g).inner_map_map _ _
      _ = inner ℝ w0 p := rfl
      _ = inner ℝ w0.val (vacuumConstant N n) := P.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
      _ = inner ℝ (gaugeWave L g w0.val) (gaugeWave L g (vacuumConstant N n)) :=
        ((gaugeWave L g).inner_map_map _ _).symm
      _ = inner ℝ w.val (vacuumConstant N n) := by rw [hw,vacuumConstant_fixed]
      _ = inner ℝ w p := (P.inner_orthogonalProjectionOnto_eq_of_mem_left _ _).symm
  exact congrArg Subtype.val he

def physicalSector {M : LocalModel N n r k} (L : PlaquetteGeometry M v) : Submodule ℝ (WaveHilbert N (n+1)) where
  carrier := {x | ∀ g : Fin v → SUN N, gaugeWave L g x = x}
  zero_mem' := fun g => map_zero _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun c _ hx g => by rw [map_smul,hx g]

theorem physicalSector_closed {M : LocalModel N n r k} (L : PlaquetteGeometry M v) :
    IsClosed (physicalSector L : Set (WaveHilbert N (n+1))) := by
  change IsClosed {x | ∀ g : Fin v → SUN N, gaugeWave L g x = x}
  rw [show {x : WaveHilbert N (n+1) | ∀ g : Fin v → SUN N, gaugeWave L g x = x} =
      ⋂ g : Fin v → SUN N, {x | gaugeWave L g x = x} by ext; simp]
  exact isClosed_iInter fun g => isClosed_eq (gaugeWave L g).continuous continuous_id

theorem physical_ground_eigen (M : LocalModel N n r k) (L : PlaquetteGeometry M v)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ x : (fullHamiltonian M κ J hκ).domain, ‖x.val‖=1 ∧
      x.val ∈ physicalSector L ∧ fullHamiltonian M κ J hκ x = fullBottom M κ J • x.val := by
  let R := fullShiftResolvent M κ J hκ
  let ell := ‖R‖
  have hell : 0 < ell := norm_pos_iff.mpr (fullShiftResolvent_ne_zero M κ J hκ)
  let p := groundProjection M κ J hκ
  have hp : 0 < ‖p.val‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact groundProjection_nonzero M κ J hκ hJ (Subtype.ext hz)
  let w := ‖p.val‖⁻¹ • p.val
  have hwNorm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hpEig : R p.val = ell • p.val := Module.End.mem_eigenspace_iff.mp p.property
  have hwEig : R w = ell • w := by
    dsimp [w]
    rw [map_smul,hpEig,smul_comm]
  have hwPhys : w ∈ physicalSector L := by
    intro g
    dsimp [w]
    rw [map_smul,groundProjection_fixed M L κ J hκ hJ g]
  let z := ell⁻¹ • w
  have hz : R z = w := by dsimp [z]; rw [map_smul,hwEig,smul_smul,inv_mul_cancel₀ hell.ne',one_smul]
  refine ⟨Harg M κ J hκ z,?_ ,?_ ,?_⟩
  · change ‖R z‖=1
    rw [hz,hwNorm]
  · change R z ∈ physicalSector L
    rw [hz]
    exact hwPhys
  · change inverseShift R (fullShiftResolvent_inj M κ J hκ) κ (inverseShift_arg _ _ _ z) =
      fullBottom M κ J • R z
    rw [inverseShift_apply,hz,← groundEnergy_eq_fullBottom M κ J hκ hJ]
    change ell⁻¹ • w-κ • w = (ell⁻¹-κ) • w
    rw [sub_smul]

end SUNRigidity
end YMMassGap
