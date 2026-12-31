module

public import Conway99.MathlibLattice

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

lemma residue_replace_column {n : ℕ} (Q : Matrix (Fin n) (Fin n) 𝔽) (i : Fin n)
    (u v : Fin n → 𝔽) :
    Q.updateCol i (fun j => Q j i + u j) *ᵥ v = Q *ᵥ v + v i • u := by
  funext j
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show v i * u j = ∑ k : Fin n, if k = i then v k * u j else 0 by simp,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases e : k = i
  · rw [e,Matrix.updateCol_apply,ite_eq_left rfl,ite_eq_left rfl]
    ring
  simp [e]

theorem residue_adjugate_rank {n : ℕ} (Q : Matrix (Fin n) (Fin n) 𝔽)
    (d : Q.det = 0) (a : Q.adjugate = 0) : Q.rank + 2 ≤ n := by
  obtain ⟨v,hv,m⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  obtain ⟨i,p⟩ := Function.ne_iff.mp hv
  let K := LinearMap.ker Q.mulVecLin
  have vK : v ∈ K := m
  have b : 0 < finrank 𝔽 K := by
    refine Nat.pos_of_ne_zero fun t => ?_
    rw [Submodule.finrank_eq_zero.mp t] at vK
    exact hv vK
  have r : Q.rank + finrank 𝔽 K = n := by
    have e := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    rw [finrank_pi,Fintype.card_fin,Matrix.finrank_range_mulVecLin] at e
    exact e
  have t : finrank 𝔽 (LinearMap.range Q.mulVecLin) < finrank 𝔽 (Fin n → 𝔽) := by
    rw [finrank_pi,Fintype.card_fin]
    rw [Matrix.finrank_range_mulVecLin]
    omega
  obtain ⟨u,hu⟩ := (LinearMap.range Q.mulVecLin).exists_of_finrank_lt t
  let y : Fin n → 𝔽 := fun j => Q j i + u j
  have g : (Q.updateCol i y).det = 0 := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,a,Matrix.zero_mulVec]
    rfl
  obtain ⟨x,hx,w⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr g
  rw [residue_replace_column] at w
  have l : x i = 0 := by
    by_contra q
    refine hu _ q ⟨-x,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_neg]
    exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans w)).symm
  rw [l,zero_smul,add_zero] at w
  let S : Submodule 𝔽 (Fin n → 𝔽) := K ⊓ LinearMap.ker (LinearMap.proj i)
  have f : S < K := lt_of_le_of_ne inf_le_left (fun e => p (show v ∈ S by rw [e]; exact vK).2)
  have j := Submodule.finrank_lt_finrank_of_lt f
  have k : 0 < finrank 𝔽 S := by
    have c : x ∈ S := ⟨w,l⟩
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [Submodule.finrank_eq_zero.mp z] at c
    exact hx c
  omega

lemma residue_det_multiple {Q R : Matrix (Fin 44) (Fin 44) ℤ} (h : SevenData Q R) :
    (49 : ℤ) ∣ Q.det := by
  obtain ⟨D,E,K,L,_,e,a,b⟩ := exists_det_49 (by norm_num) h
  have c : toRat Lᵀ * toRat D * toRat L = toRat Q := by
    have t : toRat Lᵀ = (toRat L)ᵀ := rfl
    rw [t,e,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,a,transpose_one,
      one_mul,Matrix.mul_assoc,a,mul_one]
  have f : Lᵀ * D * L = Q := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    change toRat (Lᵀ * D * L) i j = toRat Q i j
    rw [toRat_mul,toRat_mul,c]
  rw [← f,det_mul,det_mul,b]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem residue_lattice_rank {Q R : Matrix (Fin 44) (Fin 44) ℤ} (h : SevenData Q R) :
    (Q.map (Int.castRingHom 𝔽)).rank ≤ 42 := by
  obtain ⟨k,d⟩ := residue_det_multiple h
  have t := congrArg (fun M => Q.adjugate * M) h.mul
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,mul_one,d] at t
  have c : Q.adjugate = (7 * k) • R := by
    ext i j
    have u := congrArg (fun M => M i j) t
    simp only [Matrix.smul_apply,smul_eq_mul] at u ⊢
    linarith
  have a : (Q.map (Int.castRingHom 𝔽)).adjugate = 0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_adjugate,c,RingHom.mapMatrix_apply]
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_mul,
      show (Int.castRingHom 𝔽) 7 = 0 by decide,zero_mul,zero_mul,Matrix.zero_apply]
  have b : (Q.map (Int.castRingHom 𝔽)).det = 0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,d,map_mul]
    rw [show (Int.castRingHom 𝔽) 49 = 0 by decide,zero_mul]
  have z := residue_adjugate_rank _ b a
  omega

end Conway99.Correspondence
