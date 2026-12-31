module

public import Conway99.CoincidenceDensity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v r k : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "T" => contact G
local notation "Z" => doubleMove G
local notation "D" => negativeLayer G
local notation "R" => positiveLayer G
local notation "S" => thinSource G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma tip_met (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    tipWalk G w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 ≤ 1 + met w := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  obtain ⟨r,k,l,s,-⟩ := Walk.turn_form h (Walk.of q)
  change circuit G v y r k at l
  change G.Adj u r at s
  change tipWalk G x u y v ≤ _
  have uy := q.2.2.2.1
  have yr := l.2.2.2.1
  by_cases m : ∃ g, g ≠ u ∧ G.Adj g x ∧ G.Adj g r ∧ G.Adj g k
  · obtain ⟨g,gu,gx,gr,gk⟩ := m
    have c : Coincidence G r u y g k x v := ⟨s.symm,yr.symm,gr.symm,l.2.2.2.2.1,uy,gk,q.2.2.1,
      gx.symm,q.2.2.2.2.1.symm,l.2.2.2.2.2.symm,q.2.2.2.2.2.symm,gu.symm⟩
    have o : (Walk.of q).meets := ⟨r,g,k,c⟩
    unfold met
    rw [ite_eq_left o]
    linarith only [tip_two h q]
  · have first : tipWalk G x u y v ≤ 1 := by
      refine tip_single (c := u) (d := r) (s := y) fun p i j pi ij pj px iy iu jv => ?_
      have ir : i = r := Diagonal.unique h uy iu.symm iy.symm s yr
      subst i
      by_cases e : p = u
      · subst p
        exact ⟨rfl,rfl,Diagonal.unique h s pj ij uy yr.symm⟩
      have jc : j ∈ Diagonal.common G v r := Diagonal.mem_common.mpr ⟨jv.symm,ij⟩
      rw [l.parents h,mem_insert,mem_singleton] at jc
      rcases jc with rfl|rfl
      · exact (e (Diagonal.unique h yr pj.symm pi.symm uy.symm s.symm)).elim
      · exact (m ⟨p,e,px,pi,pj⟩).elim
    have n : 0 ≤ met (Walk.of q) := by unfold met; split <;> norm_num
    linarith only [first,n]

theorem tip_density (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (tipWalk G) ≤ 22869 - 9/2 * ((prismPairs G).card : ℚ) := by
  have a := sum_le_sum (s := univ) fun w _ => tip_met h w
  have b := around_walks (G := G) fun _ _ _ _ => 1
  rw [around_count h] at b
  rw [← around_walks,sum_add_distrib,← b] at a
  linarith only [a,met_total h]

lemma corner_density (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (cornerWalk G) ≤ 6237 - 9/2 * ((prismPairs G).card : ℚ) := by
  have a := around_right h (fun x u y v => cornerWalk G v y u x)
  have b := around_left h (fun x u y v => tipWalk G x u y v + -1 * 1)
  have c : aroundSum G (fun x u y v => cornerWalk G v y u x) ≤
      aroundSum G (fun x u y v => tipWalk G x u y v + -1 * 1) := by
    rw [a,b]
    refine sum_le_sum fun q _ => ?_
    split
    · next w => exact corner_tip h w.1 w.2.1 w.2.2
    · exact le_rfl
  have r1 := around_rot (G := G) fun x u y v => cornerWalk G x v y u
  have r2 := around_rot (G := G) fun x u y v => cornerWalk G u x v y
  have r3 := around_rot (G := G) fun x u y v => cornerWalk G y u x v
  have r4 := around_rev (G := G) (cornerWalk G)
  rw [around_add,around_scale (-1) fun _ _ _ _ => 1,around_count h] at c
  linarith only [c,r1,r2,r3,r4,tip_density h]

theorem moment_density (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 3698541/16 + 135/32 * ((prismPairs G).card : ℚ) := by
  let g (x y : V) : ℚ := (A * P (A * P (Matrix.single x y 1) * A) * A) x y
  have c : aroundSum G (fun x _ y _ => 8 * g x y) ≤ aroundSum G (fun x u y v =>
      226 * 1 + (prismWalk G x u y v + prismWalk G x v y u) + cornerWalk G x u y v +
        -1 * (cornerLoss G x y + turnedLoss G x y)) := by
    refine around_mono fun x u y v w => ?_
    have e := matched_split h w
    rw [← impulse_projection h w,Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at e
    simp only [g]
    linarith only [e,square_blocked h w]
  have k := around_diagonal h fun x y => g x y
  have l := around_diagonal h fun x y => cornerLoss G x y + turnedLoss G x y
  have s : tr (Z ∘ₗ Z) = ∑ x, ∑ y ∈ Diagonal.across G x, g x y := double_square_trace h
  simp only [sum_add_distrib] at l
  rw [loss_swap] at l
  rw [around_scale 8 fun x _ y _ => g x y,k,around_add,around_add,around_add,around_add,
    around_scale 226 fun _ _ _ _ => 1,around_rev (prismWalk G),
    around_scale (-1) fun x _ y _ => cornerLoss G x y + turnedLoss G x y,l,around_count h,
    prism_around h,← s] at c
  linarith only [c,corner_sum h,corner_density h]

theorem joint_density (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ T) ≤ -93555/8 - 9/16 * ((prismPairs G).card : ℚ) := by
  have a := around_diagonal h fun x y => 4 * T (Z (Matrix.single x y 1)) x y
  have b := around_mono (G := G) (F := fun x _ y _ => 4 * T (Z (Matrix.single x y 1)) x y)
    (H := fun x u y v => (-6) * 1 + 1/4 * (cornerWalk G y u x v + cornerWalk G x u y v +
      cornerWalk G v y u x + cornerWalk G u y v x)) fun x u y v w => by
        linarith only [double_contact h w]
  have r1 := around_rot (G := G) fun x u y v => cornerWalk G x v y u
  have r2 := around_rot (G := G) fun x u y v => cornerWalk G u x v y
  have r3 := around_rot (G := G) fun x u y v => cornerWalk G y u x v
  have r4 := around_rot (G := G) (cornerWalk G)
  have r5 := around_rev (G := G) (cornerWalk G)
  have r6 := around_rot (G := G) fun x u y v => cornerWalk G v y u x
  have r7 := around_rot (G := G) fun x u y v => cornerWalk G y v x u
  have r8 := around_rot (G := G) fun x u y v => cornerWalk G u y v x
  have t : tr (T ∘ₗ Z) = ∑ x, ∑ y ∈ Diagonal.across G x, T (Z (Matrix.single x y 1)) x y :=
    trace_across fun X _ _ => (contact_signs h (Z X)).out
  rw [LinearMap.trace_comp_comm',t]
  simp only [← mul_sum] at a
  rw [a,around_add,around_scale (-6) fun _ _ _ _ => 1,around_scale (1/4) fun x u y v =>
    cornerWalk G y u x v + cornerWalk G x u y v + cornerWalk G v y u x + cornerWalk G u y v x,
    around_add,around_add,around_add,around_count h] at b
  linarith only [b,r1,r2,r3,r4,r5,r6,r7,r8,corner_density h]

lemma thin_density (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 65443/2 - 785/396 * ((prismPairs G).card : ℚ) := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_tips h,tip_density h,star_bound h]

theorem layer_rank_general (h : G.IsSRGWith 99 14 1 2) {C J f g l p t : ℚ}
    (c : entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ C) (e : tr (Z ∘ₗ T) ≤ J)
    (r : 0 ≤ f) (q : 0 ≤ g) (s : 0 ≤ t) (z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l + 54*p + t * (f * (4004 + tr (Θ ∘ₗ O)))) -
      ((tr (Z ∘ₗ Z)+199584)*f^2 + (49896 + 2*J)*f*g +
        (27027 + 3 * ((prismPairs G).card : ℚ))*g^2 +
        (1056+2*tr (D ∘ₗ Z))*f*l + 792*g*l + 44*l^2 +
        2*p*(f*(tr (R ∘ₗ Z)+648)+297*g) + 54*p^2 +
        2 * t * (f^2 * C) + t^2 * (f^2 * (49588 + 22 * tr (Θ ∘ₗ O)))) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have a := weighted_rank (layerMove G f g l p) (S) (layer_dual h f g l p) s z
  have b : (Module.finrank ℚ (LinearMap.range (layerMove G f g l p)) : ℚ) ≤
      2079 - Module.finrank ℚ (squareSpace G) := by
    have k : (Module.finrank ℚ (LinearMap.range (layerMove G f g l p)) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by exact_mod_cast layer_range h f g l p
    linarith only [k]
  have m := mul_le_mul_of_nonneg_left b (sq_nonneg z)
  rw [layer_source h,source_compress h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,map_smul,
    map_smul,compress_trace h,layer_first h,layer_second h,joint_second h] at a
  simp only [smul_eq_mul] at a
  have o := mul_le_mul_of_nonneg_left (source_scaled h c f g l) (mul_nonneg zero_le_two s)
  have n := mul_le_mul_of_nonneg_left (compress_square h) (mul_nonneg (sq_nonneg t) (sq_nonneg f))
  have i := mul_le_mul_of_nonneg_left e (mul_nonneg r q)
  have j := mul_le_mul_of_nonneg_left (contact_count h) (sq_nonneg g)
  linarith only [a,m,o,n,i,j]

theorem coincidence_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 735 := by
  have t := layer_rank_general h (thin_density h) (joint_density h) (f := 2) (g := 1) (l := 81)
    (p := -6) (t := 51/50) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (736 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : ((prismPairs G).card : ℚ) ≤ 852 := by
    exact_mod_cast (show (prismPairs G).card ≤ 852 by have b := Diagonal.prism_endpoint h; omega)
  linarith only [t,k,p,moment_density h]

end Conway99.Correspondence
