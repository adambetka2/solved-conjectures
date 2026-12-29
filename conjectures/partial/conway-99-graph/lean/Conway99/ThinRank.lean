module

public import Conway99.OppositeTrace
public import Conway99.EdgeGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y B C : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma shift_sandwich_zero (h : G.IsSRGWith 99 14 1 2) (t : L X = 0) :
    A * X * A = (-12 : ℚ) • X := by
  have f := shift_centered h t
  have e := congrArg (fun M => M * A) t
  rw [shift_apply,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc X A A,adjMatrix_sq_rat h,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,f,
    smul_zero,add_zero,Matrix.zero_mul] at e
  linear_combination (norm := module) e

def thinSource (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  boundary G ∘ₗ edgeSection G ∘ₗ thinProjection G

local notation "S" => thinSource G

lemma sign_dual (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    entryPair (P X) Y = entryPair X (P Y) := by
  rw [entry_trace ((sign_proj h).map_mem X).symm,sign_adjoint h,entry_comm,
    entry_trace ((sign_proj h).map_mem Y).symm,trace_mul_comm]

lemma source_split (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    commutator G (edgeSection G B) = boundary G (edgeSection G B) + B := by
  have t := section_right h p
  rw [margin_apply] at t
  exact sub_eq_iff_eq_add'.mp t

lemma source_mixed (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    L (commutator G (edgeSection G B)) = 0 :=
  commutator_shift h (section_mem B) (section_rows h p)

lemma source_loads (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) : ℓ (edgeSection G B) = 0 := by
  funext x
  rw [← loads_ones _ x x,section_rows h p,Matrix.zero_apply,Pi.zero_apply]

lemma thin_zero_loads (p : Thin G B) : ℓ B = 0 := by
  have o : ∀ ⦃i j⦄, ¬ G.Adj i j → B i j = 0 := fun i j e => by
    by_cases d : i = j
    · exact d ▸ p.diag i
    exact p.close.2 d e
  funext i
  rw [loads_apply,← sum_subset (subset_univ (G.neighborFinset i)) fun j _ n => o (by simpa using n),
    p.zero i,Pi.zero_apply]

lemma boundary_loads (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    ℓ (boundary G (edgeSection G B)) = 0 := by
  have t := congrArg ℓ (source_split h p)
  have c : ℓ (commutator G (edgeSection G B)) = 0 := by
    funext x
    rw [← loads_ones _ x x,shift_centered h (source_mixed h p),Matrix.zero_apply,Pi.zero_apply]
  rw [c,map_add,thin_zero_loads p,add_zero] at t
  exact t.symm

lemma source_double (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    doubleMove G (boundary G (edgeSection G B)) =
      (-12 : ℚ) • boundary G (edgeSection G B) - P (A * B * A) := by
  have s := boundary_signs h (edgeSection G B)
  have t : boundary G (edgeSection G B) = commutator G (edgeSection G B) - B := by
    rw [source_split h p]; abel
  rw [double_apply,(sign_proj h).map_id _ s]
  conv_lhs => rw [t,Matrix.mul_sub,Matrix.sub_mul,shift_sandwich_zero h (source_mixed h p),map_sub,map_smul]
  rfl

lemma source_move (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) (f g l : ℚ) :
    jointMove G f g l (boundary G (edgeSection G B)) = (-f) • P (A * B * A) := by
  have s := boundary_signs h (edgeSection G B)
  have t : contact G (boundary G (edgeSection G B)) = 0 := by
    rw [contact_boundary h (section_mem B),source_loads h p,map_zero]
  have r : negativeLayer G (boundary G (edgeSection G B)) = 0 := by
    rw [negative_apply,(sign_proj h).map_id _ s,boundary_loads h p,mulVec_zero,map_zero,smul_zero]
  simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,source_double h p,t,r,
    (sign_proj h).map_id _ s]
  module

lemma source_pair (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) (r : Thin G C) :
    entryPair (boundary G (edgeSection G B)) (P (A * C * A)) =
      -(12 * entryPair B C + entryPair B (A * C * A)) := by
  have s := boundary_signs h (edgeSection G B)
  have z : entryPair (boundary G (edgeSection G B)) C = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases e : i = j
    · subst j; rw [r.diag,mul_zero]
    by_cases f : G.Adj i j
    · rw [s.edge f,zero_mul]
    rw [r.close.2 e f,mul_zero]
  have t : boundary G (edgeSection G B) = commutator G (edgeSection G B) - B := by
    rw [source_split h p]; abel
  have m (X Y : Matrix V V ℚ) : entryPair X (A * Y * A) = entryPair (A * X * A) Y := by
    rw [entry_right,entry_left,adjMatrix_transpose,Matrix.mul_assoc]
  rw [← sign_dual h,(sign_proj h).map_id _ s]
  conv_lhs => rw [t,entry_sub,m,shift_sandwich_zero h (source_mixed h p),entry_smul,
    source_split h p,entry_add,z]
  ring

lemma source_compress (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    dualMap (S) ∘ₗ jointMove G f g l ∘ₗ S = f • ((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ) := by
  apply LinearMap.ext
  intro Y
  refine entry_ext fun X => ?_
  have m (X Y : Matrix V V ℚ) : entryPair (Θ X) Y = entryPair X (Θ Y) := by rw [dual_pair,thin_dual]
  have t := LinearMap.congr_fun (thin_twice h) Y
  rw [LinearMap.comp_apply] at t
  change entryPair X (dualMap (S) (jointMove G f g l (boundary G (edgeSection G (Θ Y))))) =
    entryPair X (f • ((12 : ℚ) • Θ Y + Θ (sandwich G (Θ Y))))
  rw [← dual_pair,source_move h (thin_mem h Y),entry_smul_right]
  change -f * entryPair (boundary G (edgeSection G (Θ X))) _ = _
  rw [source_pair h (thin_mem h X) (thin_mem h Y),entry_smul_right,entry_add_right,entry_smul_right,
    ← m X (sandwich G (Θ Y)),sandwich_apply,m X (Θ Y),t]
  ring

lemma thin_sandwich (h : G.IsSRGWith 99 14 1 2) : Θ ∘ₗ sandwich G ∘ₗ Θ = Θ ∘ₗ O ∘ₗ Θ - Θ := by
  apply LinearMap.ext
  intro X
  have m (Y : Matrix V V ℚ) : Θ (edgeHalf G Y) = Θ Y := by
    have a := LinearMap.congr_fun (thin_trim h) (edgeHalf G Y)
    have b := LinearMap.congr_fun (thin_trim h) Y
    have c := LinearMap.congr_fun (trim_half (G := G)) Y
    rw [LinearMap.comp_apply] at a b c
    rw [← a,c,b]
  have t := LinearMap.congr_fun (thin_twice h) X
  rw [LinearMap.comp_apply] at t
  change Θ (sandwich G (Θ X)) = Θ (O (Θ X)) - Θ X
  rw [opposite_parts,half_thin,thin_loads h,map_zero,map_zero,sub_zero,map_add,m,t]
  abel

lemma joint_dual (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    dualMap (jointMove G f g l) = jointMove G f g l := by
  have o (X : Matrix V V ℚ) : Opposed G (jointMove G f g l X) :=
    (signs G).add_mem ((signs G).add_mem ((signs G).smul_mem _ ((signs G).add_mem
      (double_signs h X) ((signs G).smul_mem _ ((sign_proj h).map_mem X))))
      ((signs G).smul_mem _ (contact_signs h X))) ((signs G).smul_mem _ (negative_signs h X))
  have p (X : Matrix V V ℚ) : jointMove G f g l (P X) = jointMove G f g l X := by
    simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,double_factor h,contact_factor h,
      negative_factor h,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  have s {X Y : Matrix V V ℚ} (p : Opposed G X) (q : Opposed G Y) :
      (jointMove G f g l X * Y).trace = (X * jointMove G f g l Y).trace := by
    simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,double_adjoint h,sign_adjoint h,
      contact_adjoint h,negative_adjoint h p q]
  refine dual_unique fun X Y => ?_
  have a (X : Matrix V V ℚ) := (sign_proj h).map_mem X
  rw [← (sign_proj h).map_id _ (o X),sign_dual h,← p X,entry_trace (o _).symm,s (a X) (a Y),p Y,
    ← entry_trace (a X).symm,sign_dual h,(sign_proj h).map_id _ (o Y)]

lemma joint_range (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    Module.finrank ℚ (LinearMap.range (jointMove G f g l)) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by
  have p (X : Matrix V V ℚ) : jointMove G f g l (P X) = jointMove G f g l X := by
    simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,double_factor h,contact_factor h,
      negative_factor h,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  have e : (signs G).map (jointMove G f g l) = LinearMap.range (jointMove G f g l) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
    rintro _ ⟨X,rfl⟩
    exact ⟨P X,(sign_proj h).map_mem X,p X⟩
  have v := restrict_rank (signs G) (jointMove G f g l)
  rw [e,signs_dimension h] at v
  have u : squareSpace G ≤ signs G ⊓ LinearMap.ker (jointMove G f g l) := by
    refine fun X q => ⟨q.1,?_⟩
    have t : L X = 0 := q.2.2
    change jointMove G f g l X = 0
    simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,contact_apply,double_mixed h q,
      (sign_proj h).map_id _ q.1,t,map_zero,negative_mixed h q]
    module
  exact (Nat.add_le_add_left (Submodule.finrank_mono u) _).trans_eq v

lemma compress_trace (h : G.IsSRGWith 99 14 1 2) :
    tr ((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ) = 4004 + tr (Θ ∘ₗ O) := by
  have a : tr (Θ ∘ₗ O ∘ₗ Θ) = tr (Θ ∘ₗ O) := by
    rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',← LinearMap.comp_assoc,thin_twice h]
  rw [thin_sandwich h,map_add,map_sub,map_smul,a,thin_trace h,smul_eq_mul]
  ring

lemma compress_square (h : G.IsSRGWith 99 14 1 2) :
    tr (((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ) ∘ₗ ((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ)) ≤
      49588 + 22 * tr (Θ ∘ₗ O) := by
  let R := Θ ∘ₗ O ∘ₗ Θ
  have a : tr R = tr (Θ ∘ₗ O) := by
    change tr (Θ ∘ₗ O ∘ₗ Θ) = _
    rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',← LinearMap.comp_assoc,thin_twice h]
  have b : Θ ∘ₗ R = R := by
    change Θ ∘ₗ Θ ∘ₗ O ∘ₗ Θ = _
    rw [← LinearMap.comp_assoc,thin_twice h]
  have c : R ∘ₗ Θ = R := by
    change (Θ ∘ₗ O ∘ₗ Θ) ∘ₗ Θ = _
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,thin_twice h]
  have e : dualMap R = R := by
    change dualMap (Θ ∘ₗ O ∘ₗ Θ) = _
    rw [dual_comp,dual_comp,thin_dual,opposite_dual,LinearMap.comp_assoc]
  have n : tr (R ∘ₗ R) ≤ 5544 := by
    have t : tr (R ∘ₗ R) = entryNorm R := by rw [norm_trace,e]
    have r : R = Θ ∘ₗ (Q ∘ₗ O ∘ₗ Θ) := by
      change Θ ∘ₗ O ∘ₗ Θ = _
      rw [← LinearMap.comp_assoc (O ∘ₗ Θ),thin_trim h]
    have w : dualMap (Q ∘ₗ O ∘ₗ Θ) = Θ ∘ₗ (O ∘ₗ Q) := by
      rw [dual_comp,dual_comp,thin_dual,opposite_dual,trim_dual,LinearMap.comp_assoc]
    have x : dualMap (O ∘ₗ Q) = Q ∘ₗ O := by rw [dual_comp,trim_dual,opposite_dual]
    rw [t,r]
    refine (norm_shrinks (thin_twice h) thin_dual _).trans ?_
    rw [← norm_dual,w]
    refine (norm_shrinks (thin_twice h) thin_dual _).trans ?_
    rw [← norm_dual,x]
    exact opposite_norm h
  have d : (12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ = (11 : ℚ) • Θ + R := by
    rw [thin_sandwich h]
    module
  rw [d,LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add,LinearMap.smul_comp,
    LinearMap.comp_smul,LinearMap.smul_comp,LinearMap.comp_smul,thin_twice h,b,c]
  simp only [map_add,map_smul,smul_eq_mul,thin_trace h,a]
  linarith only [n]

lemma source_norm (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    entryNorm (jointMove G f g l ∘ₗ S) ≤ f^2 * 41580 := by
  have t : jointMove G f g l ∘ₗ S = (-f) • (P ∘ₗ sandwich G ∘ₗ Θ) := by
    apply LinearMap.ext
    intro X
    change jointMove G f g l (boundary G (edgeSection G (Θ X))) = (-f) • P (sandwich G (Θ X))
    rw [source_move h (thin_mem h X),sandwich_apply]
  have r (R : Module.End ℚ (Matrix V V ℚ)) : entryNorm ((-f) • R) = f^2 * entryNorm R := by
    simp only [entryNorm,LinearMap.smul_apply,entry_smul,entry_smul_right,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have w : dualMap (P ∘ₗ sandwich G ∘ₗ Θ) = Θ ∘ₗ (Q ∘ₗ sandwich G ∘ₗ P) := by
    have p : dualMap (P) = P := dual_unique (sign_dual h)
    rw [dual_comp,dual_comp,thin_dual,sandwich_dual,p,← LinearMap.comp_assoc (sandwich G ∘ₗ P),
      thin_trim h,LinearMap.comp_assoc]
  rw [t,r]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← norm_dual,w]
  exact (norm_shrinks (thin_twice h) thin_dual _).trans (sandwich_trim h)

theorem thin_rank_test (h : G.IsSRGWith 99 14 1 2) {f g l t : ℚ} (p : 0 ≤ g) (r : g ≤ f)
    (s : 0 ≤ t) (z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l + t * (f * (4004 + tr (Θ ∘ₗ O)))) -
      ((tr (doubleMove G ∘ₗ doubleMove G)+199584)*f^2 + 29106*f*g + 27027*g^2 +
        (1056+2*tr (negativeLayer G ∘ₗ doubleMove G))*f*l + 792*g*l + 44*l^2 +
        2 * t * (f^2 * 41580) + t^2 * (f^2 * (49588 + 22 * tr (Θ ∘ₗ O)))) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have a := weighted_rank (jointMove G f g l) (S) (joint_dual h f g l) s z
  have b : (Module.finrank ℚ (LinearMap.range (jointMove G f g l)) : ℚ) ≤
      2079 - Module.finrank ℚ (squareSpace G) := by
    have c : (Module.finrank ℚ (LinearMap.range (jointMove G f g l)) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by exact_mod_cast joint_range h f g l
    linarith only [c]
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg z)
  rw [source_compress h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,map_smul,map_smul,
    compress_trace h,joint_first h,joint_second h] at a
  simp only [smul_eq_mul] at a
  have d := mul_le_mul_of_nonneg_left (source_norm h f g l) (mul_nonneg zero_le_two s)
  have e := mul_le_mul_of_nonneg_left (compress_square h) (mul_nonneg (sq_nonneg t) (sq_nonneg f))
  have i := mul_le_mul_of_nonneg_left (joint_trace h) (mul_nonneg (p.trans r) p)
  have j := mul_le_mul_of_nonneg_left (contact_trace h) (mul_nonneg p (sub_nonneg.mpr r))
  linarith only [a,c,d,e,i,j]

theorem thin_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 790 := by
  have t := thin_rank_test h (f := 2) (g := 1) (l := 81) (t := 17/20)
    (by norm_num) (by norm_num) (by norm_num) 42
  by_contra! e
  have k : (791 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,k,prism_square_moment h,slope_trace h,thin_opposite h]

theorem thin_bounds (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    288 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 790 ∧
    57 ≤ Module.finrank ℚ (primitive c) ∧ Module.finrank ℚ (primitive c) ≤ 559 := by
  have t := thin_upper h
  have u := dimension_sum h
  have k := edge_ten h
  have e := primitive_exact h c
  omega

end Conway99.Correspondence
