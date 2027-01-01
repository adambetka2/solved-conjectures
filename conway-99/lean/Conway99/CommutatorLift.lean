module

public import Conway99.HarmonicProjector

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G
local notation "Q_H" => harmonicProjection G
local notation "Q_R" => symCrossProjection G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def centeredSkew (V : Type*) [Fintype V] : Submodule ℚ (Matrix V V ℚ) where
  carrier := {Z | Zᵀ = -Z ∧ loads V Z = 0}
  add_mem' := by
    rintro X Y ⟨sx,lx⟩ ⟨sy,ly⟩
    exact ⟨by rw [transpose_add,sx,sy,neg_add],by rw [map_add,lx,ly,add_zero]⟩
  zero_mem' := ⟨by simp,map_zero _⟩
  smul_mem' := by
    rintro c X ⟨sx,lx⟩
    exact ⟨by rw [transpose_smul,sx,smul_neg],by rw [map_smul,lx,smul_zero]⟩

omit [DecidableEq V] in
lemma entryBilin_symm (W : Submodule ℚ (Matrix V V ℚ)) :
    LinearMap.IsSymm
      ({ toFun X :=
          { toFun Y := entryPair X.val Y.val
            map_add' Y U := entry_add_right Y.val U.val X.val
            map_smul' c Y := by
              change entryPair X.val (c • Y.val) = c * entryPair X.val Y.val
              exact entry_smul_right c Y.val X.val }
         map_add' X Y := LinearMap.ext fun U => entry_add X.val Y.val U.val
         map_smul' c X := LinearMap.ext fun U => entry_smul c X.val U.val } :
        LinearMap.BilinForm ℚ W) :=
  ⟨fun X Y => entry_comm X.val Y.val⟩

lemma exists_orth_proj (W : Submodule ℚ (Matrix V V ℚ)) :
    ∃ P : Module.End ℚ (Matrix V V ℚ), LinearMap.IsProj W P ∧ dualMap P = P := by
  let B : LinearMap.BilinForm ℚ W :=
    { toFun X :=
        { toFun Y := entryPair X.val Y.val
          map_add' Y U := entry_add_right Y.val U.val X.val
          map_smul' c Y := by
            change entryPair X.val (c • Y.val) = c * entryPair X.val Y.val
            exact entry_smul_right c Y.val X.val }
      map_add' X Y := LinearMap.ext fun U => entry_add X.val Y.val U.val
      map_smul' c X := LinearMap.ext fun U => entry_smul c X.val U.val }
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (entryBilin_symm W)
  have pos (i : Fin (Module.finrank ℚ W)) : entryPair (b i).val (b i).val ≠ 0 := fun e =>
    b.ne_zero i (Subtype.ext (entry_zero e))
  let P : Module.End ℚ (Matrix V V ℚ) :=
    { toFun X := ∑ i, (entryPair (b i).val X / entryPair (b i).val (b i).val) • (b i).val
      map_add' X Y := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [entry_add_right,add_div,add_smul]
      map_smul' c X := by
        rw [smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [entry_smul_right,mul_div_assoc,smul_smul,RingHom.id_apply] }
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · intro X
    change (∑ i, (entryPair (b i).val X / entryPair (b i).val (b i).val) • (b i).val) ∈ W
    exact Submodule.sum_mem W fun i _ => W.smul_mem _ (b i).property
  · intro X p
    have e := congrArg W.subtype (b.sum_repr ⟨X,p⟩)
    rw [map_sum] at e
    simp only [map_smul,Submodule.coe_subtype] at e
    change (∑ i, (entryPair (b i).val X / entryPair (b i).val (b i).val) • (b i).val) = X
    rw [← e]
    refine sum_congr rfl fun i _ => ?_
    have coeff : entryPair (b i).val X =
        b.repr ⟨X,p⟩ i * entryPair (b i).val (b i).val := by
      have r := congrArg (B (b i)) (b.sum_repr ⟨X,p⟩)
      rw [map_sum,sum_eq_single i] at r
      · change B (b i) ⟨X,p⟩ = _
        rw [← r,map_smul,smul_eq_mul]
        rfl
      · intro j _ n
        have g : B (b i) (b j) = 0 := hb n.symm
        rw [map_smul,g,smul_zero]
      · simp
    rw [e,coeff,mul_div_cancel_right₀ _ (pos i)]
  · refine dual_unique fun X Y => ?_
    change entryPair (∑ i, (entryPair (b i).val X / entryPair (b i).val (b i).val) • (b i).val) Y =
      entryPair X (∑ i, (entryPair (b i).val Y / entryPair (b i).val (b i).val) • (b i).val)
    have lhs : entryPair (∑ i, (entryPair (b i).val X / entryPair (b i).val (b i).val) • (b i).val) Y =
        ∑ i, (entryPair (b i).val X / entryPair (b i).val (b i).val) * entryPair (b i).val Y := by
      induction (univ : Finset (Fin (Module.finrank ℚ W))) using Finset.cons_induction with
      | empty => simp [entryPair]
      | cons a s ha ih =>
          rw [sum_cons,sum_cons,entry_add,entry_smul,ih]
    have rhs : entryPair X (∑ i, (entryPair (b i).val Y / entryPair (b i).val (b i).val) • (b i).val) =
        ∑ i, (entryPair (b i).val Y / entryPair (b i).val (b i).val) * entryPair X (b i).val := by
      induction (univ : Finset (Fin (Module.finrank ℚ W))) using Finset.cons_induction with
      | empty => simp [entryPair]
      | cons a s ha ih =>
          rw [sum_cons,sum_cons,entry_add_right,entry_smul_right,ih]
    rw [lhs,rhs]
    refine sum_congr rfl fun i _ => ?_
    rw [entry_comm X (b i).val]
    ring

lemma commutator_mem_mixed (h : G.IsSRGWith 99 14 1 2) (p : Z ∈ centeredSkew V) :
    commutator G Z ∈ mixed G := by
  have zr : Z * J = 0 := by
    ext i j
    rw [loads_ones,p.2,Pi.zero_apply,Matrix.zero_apply]
  have zl : J * Z = 0 := by
    have t := congrArg transpose zr
    rw [transpose_mul,onesMatrix_transpose,p.1,Matrix.mul_neg,transpose_zero,neg_eq_zero] at t
    exact t
  refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
  · change (commutator G Z)ᵀ = commutator G Z
    rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,p.1,
      TriangleForest.adjMatrix_transpose,Matrix.neg_mul,Matrix.mul_neg]
    abel
  · rw [commutator_difference h,zl,zr,sub_self,smul_zero]

omit [DecidableEq V] in
lemma commutator_of_centeredSym_mem_skew (h : G.IsSRGWith 99 14 1 2) (p : X ∈ centeredSym V) :
    commutator G X ∈ centeredSkew V := by
  have s : X.IsSymm := p.1
  have xr : X * J = 0 := by
    ext i j
    rw [loads_ones,show loads V X = 0 from p.2,Pi.zero_apply,Matrix.zero_apply]
  refine ⟨?_,?_⟩
  · rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,s.eq,
      TriangleForest.adjMatrix_transpose,neg_sub]
  · funext i
    rw [← loads_ones _ i i,commutator_apply,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      xr,Matrix.mul_zero,adjMatrix_mul_ones h,Matrix.mul_smul,xr,smul_zero,sub_self,
      Matrix.zero_apply,Pi.zero_apply]

lemma mixed_eq_commutator_centeredSkew (h : G.IsSRGWith 99 14 1 2) :
    (centeredSkew V).map (commutator G) = mixed G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨Z,p,rfl⟩
    exact commutator_mem_mixed h p
  · intro X p
    refine ⟨(1/49 : ℚ) • commutator G X,
      (centeredSkew V).smul_mem _ (commutator_of_centeredSym_mem_skew h (mixed_le_centeredSym h p)),?_⟩
    rw [map_smul,mixed_double h p,smul_smul]
    norm_num

lemma commutator_harmonic_zero (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    commutator G (Q_H X) = 0 := by
  have p := (harmonic_proj h).map_mem X
  obtain ⟨U,u,W,w,e⟩ := Submodule.mem_sup.mp p
  rw [← e,map_add]
  have aU : A * U = U * A := by
    have r := (positive_iff_block.mp u).2
    have l := congrArg transpose r
    rw [transpose_mul,TriangleForest.adjMatrix_transpose,u.1.eq,transpose_smul,u.1.eq] at l
    rw [l,r]
  have aW : A * W = W * A := by
    have r := (negative_iff_block.mp w).2
    have l := congrArg transpose r
    rw [transpose_mul,TriangleForest.adjMatrix_transpose,w.1.eq,transpose_smul,w.1.eq] at l
    rw [l,r]
  rw [commutator_apply,commutator_apply,aU,aW,sub_self,sub_self,add_zero]

theorem double_commutator_eq_cross (h : G.IsSRGWith 99 14 1 2) (p : X ∈ centeredSym V) :
    commutator G (commutator G X) = (49 : ℚ) • Q_R X := by
  have s := centered_sym_split (G := G) p
  conv_lhs => rw [← s]
  rw [map_add,commutator_harmonic_zero h,zero_add,mixed_double h ((symCross_proj h).map_mem X)]

theorem commutator_lift_kernel_dim (h : G.IsSRGWith 99 14 1 2)
    (U : Submodule ℚ (Matrix V V ℚ))
    (hd : centeredSigns G ⊓ U = ⊥)
    (hl : U ≤ centeredSigns G ⊔ mixed G) :
    Module.finrank ℚ ↥((centeredSigns G ⊔ U) ⊓ mixed G) =
      Module.finrank ℚ (squareSpace G) + Module.finrank ℚ U := by
  let D := centeredSigns G
  let W := D ⊔ U
  have hW_le : W ≤ D ⊔ mixed G := sup_le le_sup_left hl
  have hmod : D ⊔ (W ⊓ mixed G) = W := by
    refine le_antisymm (sup_le le_sup_left inf_le_left) ?_
    intro X p
    obtain ⟨d,hd',r,hr,rfl⟩ := Submodule.mem_sup.mp (hW_le p)
    have hrW : r ∈ W := by
      have t := W.sub_mem p (Submodule.mem_sup_left hd')
      simpa using t
    exact Submodule.add_mem_sup hd' ⟨hrW,hr⟩
  have hinf : D ⊓ (W ⊓ mixed G) = squareSpace G := by
    refine le_antisymm ?_ ?_
    · rintro X ⟨p,_,q⟩
      exact ⟨p.1,q⟩
    · intro X p
      exact ⟨squareSpace_le_centeredSigns h p,
        Submodule.mem_sup_left (squareSpace_le_centeredSigns h p),p.2⟩
  have a := Submodule.finrank_sup_add_finrank_inf_eq D (W ⊓ mixed G)
  have b := Submodule.finrank_sup_add_finrank_inf_eq D U
  rw [hmod,hinf] at a
  rw [hd,finrank_bot,add_zero] at b
  change Module.finrank ℚ W + Module.finrank ℚ (squareSpace G) =
    Module.finrank ℚ D + Module.finrank ℚ ↥((centeredSigns G ⊔ U) ⊓ mixed G) at a
  change Module.finrank ℚ W = Module.finrank ℚ D + Module.finrank ℚ U at b
  omega

theorem commutator_lift_rank_invariance (h : G.IsSRGWith 99 14 1 2)
    (U : Submodule ℚ (Matrix V V ℚ))
    (hc : U ≤ centeredSym V)
    (hd : centeredSigns G ⊓ U = ⊥)
    (hl : U ≤ centeredSigns G ⊔ mixed G)
    (P_W : Module.End ℚ (Matrix V V ℚ))
    (hp : LinearMap.IsProj (centeredSigns G ⊔ U) P_W)
    (hs : dualMap P_W = P_W) :
    Module.finrank ℚ (LinearMap.range (P_W ∘ₗ Q_H ∘ₗ P_W)) +
      Module.finrank ℚ (squareSpace G) = 1981 := by
  let W := centeredSigns G ⊔ U
  let T := P_W ∘ₗ Q_H ∘ₗ P_W
  have hW_sym : W ≤ centeredSym V :=
    sup_le (fun _ p => ⟨(show Opposed G _ from p.1).symm,p.2⟩) hc
  have hran : W.map T = LinearMap.range T := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩; exact ⟨X,rfl⟩
    · rintro _ ⟨X,rfl⟩
      refine ⟨P_W X,hp.map_mem X,?_⟩
      change P_W (Q_H (P_W (P_W X))) = P_W (Q_H (P_W X))
      rw [hp.map_id _ (hp.map_mem X)]
  have hker : W ⊓ LinearMap.ker T = W ⊓ mixed G := by
    refine le_antisymm ?_ ?_
    · rintro X ⟨pW,hT⟩
      have hPW : P_W X = X := hp.map_id X pW
      have h0 : P_W (Q_H X) = 0 := by
        have e : T X = 0 := hT
        change P_W (Q_H (P_W X)) = 0 at e
        rwa [hPW] at e
      have hQH0 : Q_H X = 0 := by
        apply entry_zero
        have a : entryPair (Q_H X) (Q_H X) = entryPair X (P_W (Q_H X)) := by
          rw [dual_pair Q_H,harmonic_dual,← LinearMap.comp_apply,harmonic_twice h,
            ← hPW,dual_pair P_W,hs,hPW]
        rw [a,h0]
        simp [entryPair]
      have s := centered_sym_split (G := G) (hW_sym pW)
      rw [hQH0,zero_add] at s
      exact ⟨pW,s ▸ (symCross_proj h).map_mem X⟩
    · rintro X ⟨pW,pM⟩
      refine ⟨pW,LinearMap.mem_ker.mpr ?_⟩
      change P_W (Q_H (P_W X)) = 0
      have q0 : Q_H (Q_R X) = 0 := LinearMap.congr_fun (harmonic_comp_symCross h) X
      rw [hp.map_id X pW,← (symCross_proj h).map_id X pM,q0,map_zero]
  have rr := restrict_rank W T
  rw [hran,hker] at rr
  have dk := commutator_lift_kernel_dim h U hd hl
  have dW := Submodule.finrank_sup_add_finrank_inf_eq (centeredSigns G) U
  rw [hd,finrank_bot,add_zero,centered_signs_dim h] at dW
  dsimp only [W,T] at rr dW
  omega

theorem commutator_lift_from_skew (h : G.IsSRGWith 99 14 1 2)
    (S : Submodule ℚ (Matrix V V ℚ)) (hS : S ≤ centeredSkew V)
    (P_D0 : Module.End ℚ (Matrix V V ℚ)) (hpD : LinearMap.IsProj (centeredSigns G) P_D0)
    (P_W : Module.End ℚ (Matrix V V ℚ))
    (hpW : LinearMap.IsProj
      (centeredSigns G ⊔ (S.map (commutator G)).map (LinearMap.id - P_D0)) P_W)
    (hsW : dualMap P_W = P_W) :
    Module.finrank ℚ (LinearMap.range (P_W ∘ₗ Q_H ∘ₗ P_W)) +
      Module.finrank ℚ (squareSpace G) = 1981 := by
  let U := (S.map (commutator G)).map (LinearMap.id - P_D0)
  have hD_sym : centeredSigns G ≤ centeredSym V :=
    fun _ p => ⟨(show Opposed G _ from p.1).symm,p.2⟩
  have hc : U ≤ centeredSym V := by
    rintro _ ⟨_,⟨Z,pZ,rfl⟩,rfl⟩
    exact (centeredSym V).sub_mem (mixed_le_centeredSym h (commutator_mem_mixed h (hS pZ)))
      (hD_sym (hpD.map_mem _))
  have hd : centeredSigns G ⊓ U = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨pD,⟨Y,_,rfl⟩⟩
    apply (Submodule.mem_bot ℚ).mpr
    have e := hpD.map_id _ pD
    change P_D0 (Y - P_D0 Y) = Y - P_D0 Y at e
    rw [map_sub,hpD.map_id _ (hpD.map_mem Y),sub_self] at e
    exact e.symm
  have hl : U ≤ centeredSigns G ⊔ mixed G := by
    rintro _ ⟨_,⟨Z,pZ,rfl⟩,rfl⟩
    have e : commutator G Z - P_D0 (commutator G Z) =
        (-P_D0 (commutator G Z)) + commutator G Z := by abel
    change commutator G Z - P_D0 (commutator G Z) ∈ _
    rw [e]
    exact Submodule.add_mem_sup ((centeredSigns G).neg_mem (hpD.map_mem _))
      (commutator_mem_mixed h (hS pZ))
  exact commutator_lift_rank_invariance h U hc hd hl P_W hpW hsW

theorem commutator_lift_exact_saturation (h : G.IsSRGWith 99 14 1 2)
    (P_D0 : Module.End ℚ (Matrix V V ℚ)) (hpD : LinearMap.IsProj (centeredSigns G) P_D0) :
    let S_sat := (centeredSigns G).map (commutator G)
    let W_sat := centeredSigns G ⊔ (S_sat.map (commutator G)).map (LinearMap.id - P_D0)
    ∃ P_W : Module.End ℚ (Matrix V V ℚ),
      LinearMap.IsProj W_sat P_W ∧
      dualMap P_W = P_W ∧
      (P_W ∘ₗ Q_H ∘ₗ P_W) ∘ₗ (P_W ∘ₗ Q_H ∘ₗ P_W) = P_W ∘ₗ Q_H ∘ₗ P_W ∧
      tr (P_W ∘ₗ Q_H ∘ₗ P_W) + Module.finrank ℚ (squareSpace G) = 1981 ∧
      tr ((P_W ∘ₗ Q_H ∘ₗ P_W) ∘ₗ (P_W ∘ₗ Q_H ∘ₗ P_W)) +
        Module.finrank ℚ (squareSpace G) = 1981 := by
  intro S_sat W_sat
  have hS : S_sat ≤ centeredSkew V := by
    rintro _ ⟨X,pX,rfl⟩
    exact commutator_of_centeredSym_mem_skew h ⟨(show Opposed G X from pX.1).symm,pX.2⟩
  obtain ⟨P_W,hpW,hsW⟩ := exists_orth_proj W_sat
  have hQH_inv : ∀ X ∈ W_sat, Q_H X ∈ W_sat := by
    intro X pX
    have hD_mem : ∀ Y ∈ centeredSigns G, Q_H Y ∈ W_sat := by
      intro Y pY
      have hY_sym : Y ∈ centeredSym V := ⟨(show Opposed G Y from pY.1).symm,pY.2⟩
      have h49 : Q_R Y = (1/49 : ℚ) • commutator G (commutator G Y) := by
        rw [double_commutator_eq_cross h hY_sym,smul_smul]
        norm_num
      have hQR_mem : Q_R Y ∈ W_sat := by
        rw [h49]
        apply W_sat.smul_mem
        have c_mem : commutator G (commutator G Y) ∈ S_sat.map (commutator G) :=
          ⟨commutator G Y,⟨Y,pY,rfl⟩,rfl⟩
        have u_mem : commutator G (commutator G Y) - P_D0 (commutator G (commutator G Y)) ∈ W_sat :=
          Submodule.mem_sup_right ⟨commutator G (commutator G Y),c_mem,rfl⟩
        have d_mem : P_D0 (commutator G (commutator G Y)) ∈ W_sat :=
          Submodule.mem_sup_left (hpD.map_mem _)
        have e : commutator G (commutator G Y) =
            P_D0 (commutator G (commutator G Y)) +
              (commutator G (commutator G Y) - P_D0 (commutator G (commutator G Y))) := by abel
        rw [e]
        exact W_sat.add_mem d_mem u_mem
      have sp := centered_sym_split (G := G) hY_sym
      have e : Q_H Y = Y - Q_R Y := eq_sub_of_add_eq sp
      rw [e]
      exact W_sat.sub_mem (Submodule.mem_sup_left pY) hQR_mem
    obtain ⟨d,hd,u,hu,rfl⟩ := Submodule.mem_sup.mp pX
    obtain ⟨_,⟨Z,pZ,rfl⟩,rfl⟩ := hu
    have hZ_mix : commutator G Z ∈ mixed G := commutator_mem_mixed h (hS pZ)
    have hQH_Z : Q_H (commutator G Z) = 0 := by
      have q0 : Q_H (Q_R (commutator G Z)) = 0 := LinearMap.congr_fun (harmonic_comp_symCross h) _
      rwa [(symCross_proj h).map_id _ hZ_mix] at q0
    change Q_H (d + (commutator G Z - P_D0 (commutator G Z))) ∈ W_sat
    rw [map_add,map_sub,hQH_Z,zero_sub]
    exact W_sat.add_mem (hD_mem d hd) (W_sat.neg_mem (hD_mem _ (hpD.map_mem _)))
  let T := P_W ∘ₗ Q_H ∘ₗ P_W
  have hT_eq : T = Q_H ∘ₗ P_W := by
    apply LinearMap.ext
    intro X
    change P_W (Q_H (P_W X)) = Q_H (P_W X)
    exact hpW.map_id _ (hQH_inv _ (hpW.map_mem X))
  have hT_sq : T ∘ₗ T = T := by
    apply LinearMap.ext
    intro X
    have h1 : T X = Q_H (P_W X) := LinearMap.congr_fun hT_eq X
    have h2 : Q_H (Q_H (P_W X)) = Q_H (P_W X) := LinearMap.congr_fun (harmonic_twice h) (P_W X)
    change P_W (Q_H (P_W (T X))) = T X
    rw [h1,hpW.map_id _ (hQH_inv _ (hpW.map_mem X)),h2,hpW.map_id _ (hQH_inv _ (hpW.map_mem X))]
  have hT_proj : LinearMap.IsProj (LinearMap.range T) T := by
    refine ⟨fun X => ⟨X,rfl⟩,?_⟩
    rintro _ ⟨X,rfl⟩
    exact LinearMap.congr_fun hT_sq X
  have htr : tr T = (Module.finrank ℚ (LinearMap.range T) : ℚ) := hT_proj.trace
  have hrk := commutator_lift_from_skew h S_sat hS P_D0 hpD P_W hpW hsW
  have hrk_q : (Module.finrank ℚ (LinearMap.range T) : ℚ) +
      (Module.finrank ℚ (squareSpace G) : ℚ) = 1981 := by
    exact_mod_cast hrk
  refine ⟨P_W,hpW,hsW,hT_sq,?_,?_⟩
  · rw [htr]
    exact hrk_q
  · rw [hT_sq,htr]
    exact hrk_q

end Conway99.Correspondence
