module

public import Conway99.BalancedCommutation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

def farMode (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (r : ℚ) :=
  symSpace V ⊓ LinearMap.ker (closeProjection G) ⊓
    LinearMap.ker (LinearMap.mulRight ℚ (G.adjMatrix ℚ) - r • LinearMap.id)

def exchangeDiagonals (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  LinearMap.id - (2 : ℚ) • signProjection G

def pairedModes (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  farMode G 3 ⊓ (farMode G (-4)).comap (exchangeDiagonals G)

lemma far_mode_iff {r : ℚ} : X ∈ farMode G r ↔
    X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧ X * A = r • X := by
  constructor
  · rintro ⟨⟨s,t⟩,q⟩
    obtain ⟨d,a⟩ := (close_zero_iff s).mp t
    exact ⟨s,d,a,sub_eq_zero.mp q⟩
  rintro ⟨s,d,a,t⟩
  exact ⟨⟨s,(close_zero_iff s).mpr ⟨d,a⟩⟩,LinearMap.mem_ker.mpr (sub_eq_zero.mpr t)⟩

lemma far_mode_shift {r : ℚ} (p : X ∈ farMode G r) :
    L X = (2*r+1) • X ∧ K X = 0 := by
  obtain ⟨s,_,_,e⟩ := far_mode_iff.mp p
  have t := congrArg transpose e
  rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,transpose_smul,s.eq] at t
  rw [shift_apply,commutator_apply,t,e,sub_self]
  refine ⟨?_,rfl⟩
  module

lemma exchange_entry (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm)
    (q : circuit G x u y v) : exchangeDiagonals G X x y = X u v := by
  change (X - (2 : ℚ) • P X) x y = _
  rw [Matrix.sub_apply,Matrix.smul_apply,sign_circuit h _ q,s.apply x y,s.apply u v,smul_eq_mul]
  ring

theorem paired_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ pairedModes G ↔ X ∈ farMode G 3 ∧ ∃ Y ∈ farMode G (-4),
      ∀ ⦃i a j b⦄, circuit G i a j b → Y i j = X a b := by
  constructor
  · exact fun p => ⟨p.1,exchangeDiagonals G X,p.2,
      fun _ _ _ _ => exchange_entry h (far_mode_iff.mp p.1).1⟩
  rintro ⟨x, Y,y,q⟩
  refine ⟨x,Submodule.mem_comap.mpr ?_⟩
  have t : exchangeDiagonals G X = Y := by
    obtain ⟨s,d,a,_⟩ := far_mode_iff.mp x
    obtain ⟨_,f,g,_⟩ := far_mode_iff.mp y
    have e : Opposed G (P X) := (sign_proj h).map_mem X
    ext i j
    by_cases b : i = j
    · subst j
      change (X - (2 : ℚ) • P X) i i = _
      rw [Matrix.sub_apply,Matrix.smul_apply,d,e.diag,f,smul_zero,sub_zero]
    by_cases m : G.Adj i j
    · change (X - (2 : ℚ) • P X) i j = _
      rw [Matrix.sub_apply,Matrix.smul_apply,a m,e.edge m,g m,smul_zero,sub_zero]
    obtain ⟨u,v,c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨b,m⟩)
    rw [exchange_entry h s c,q c]
  rwa [t]

lemma paired_formula (p : X ∈ pairedModes G) :
    L (P X) = (7 : ℚ) • (X - P X) ∧ K (P X) = 0 := by
  obtain ⟨d,k⟩ := far_mode_shift p.1
  obtain ⟨a,b⟩ := far_mode_shift (show X - (2 : ℚ) • P X ∈ farMode G (-4) from p.2)
  rw [map_sub,map_smul,d] at a
  rw [map_sub,map_smul,k] at b
  constructor
  · linear_combination (norm := module) (-1/2 : ℚ) • a
  · linear_combination (norm := module) (-1/2 : ℚ) • b

theorem paired_projection (h : G.IsSRGWith 99 14 1 2) (p : X ∈ pairedModes G) :
    P X ∈ commutingBalance G := by
  have z : Opposed G (P X) := (sign_proj h).map_mem X
  obtain ⟨t,k⟩ := paired_formula p
  have zero : P (L (P X)) = 0 := by
    rw [t,map_smul,map_sub,(sign_proj h).map_id _ z,sub_self,smul_zero]
  refine ⟨⟨z,?_,fun _ _ _ _ => zero_projection_equal h (shift_symm z.symm) zero⟩,k⟩
  intro i j e
  have s := z.shift_edge h e
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,sub_eq_zero.mp k,z.edge e] at s
  linarith
lemma commuting_sign_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ commutingBalance G) :
    P (L X) = 0 := (commuting_shift h p).1.1.2

lemma commuting_modes (h : G.IsSRGWith 99 14 1 2) (p : X ∈ commutingBalance G) :
    X + (1/7 : ℚ) • L X ∈ farMode G 3 ∧ -X + (1/7 : ℚ) • L X ∈ farMode G (-4) := by
  have t : Balanced G X := p.1
  have a : L X = X * A + X * A + X := by rw [shift_apply,commuting_pair p]
  have z : X * (A * A) = (12 : ℚ) • X - X * A := by
    rw [adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,t.toOpposed.balanced h t.edge_sum,smul_zero,add_zero]
  have b := (shift_symm (G := G) t.symm).smul (1/7 : ℚ)
  constructor
  · refine far_mode_iff.mpr ⟨t.symm.add b,fun i => ?_,fun i j e => ?_,?_⟩
    · rw [Matrix.add_apply,Matrix.smul_apply,t.shift_diag,t.diag,smul_zero,add_zero]
    · rw [Matrix.add_apply,Matrix.smul_apply,t.shift_edge h e,t.edge e,smul_zero,add_zero]
    rw [a,Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,z]
    module
  refine far_mode_iff.mpr ⟨t.symm.neg.add b,fun i => ?_,fun i j e => ?_,?_⟩
  · rw [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,t.shift_diag,t.diag,
      smul_zero,neg_zero,add_zero]
  · rw [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,t.shift_edge h e,t.edge e,
      smul_zero,neg_zero,add_zero]
  rw [a,Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,Matrix.neg_mul,
    Matrix.mul_assoc,z]
  module

theorem paired_image (h : G.IsSRGWith 99 14 1 2) :
    (pairedModes G).map P = commutingBalance G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨X,p,rfl⟩
    exact paired_projection h p
  intro X p
  have t : Balanced G X := p.1
  have e : P (X + (1/7 : ℚ) • L X) = X := by
    rw [map_add,map_smul,commuting_sign_zero h p,(sign_proj h).map_id _ t.toOpposed,
      smul_zero,add_zero]
  obtain ⟨a,b⟩ := commuting_modes h p
  refine ⟨_,⟨a,Submodule.mem_comap.mpr ?_⟩,e⟩
  change X + (1/7 : ℚ) • L X - (2 : ℚ) • P (X + (1/7 : ℚ) • L X) ∈ farMode G (-4)
  rwa [e,show X + (1/7 : ℚ) • L X - (2 : ℚ) • X = -X + (1/7 : ℚ) • L X by module]

theorem paired_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (pairedModes G) = Module.finrank ℚ (commutingBalance G) := by
  have i : pairedModes G ⊓ LinearMap.ker P = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨p,q⟩
    have d := (paired_formula p).1
    rw [show P X = 0 from q,map_zero,sub_zero,eq_comm,smul_eq_zero] at d
    exact (Submodule.mem_bot ℚ).mpr (d.resolve_left (by norm_num))
  have a := restrict_rank (pairedModes G) P
  rw [paired_image h,i,finrank_bot,add_zero] at a
  exact a.symm

theorem paired_lower (h : G.IsSRGWith 99 14 1 2) :
    43 + Module.finrank ℚ (silent G) + 2 * Module.finrank ℚ (pairedModes G) ≤
      Module.finrank ℚ (balancedSpace G) := by
  rw [paired_rank h]
  exact commuting_double h

end Conway99.Correspondence
