module

public import Conway99.SquareOperator

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y B : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "M" => edgeHalf G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "P₀" => centeredSignProj G
local notation "K₀" => squareOperator G
local notation "Sₜ" => thinSource G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma thin_off_zero (p : Thin G B) {i j : V} (e : ¬ G.Adj i j) : B i j = 0 := by
  by_cases d : i = j
  · exact d ▸ p.diag i
  exact p.close.2 d e

lemma thin_half_fixed (p : Thin G B) : M B = B :=
  half_fixed p.close.1 fun _ _ e => thin_off_zero p e

lemma thin_edge_shift (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) : M (L B) = 0 := by
  have c (x y : V) (e : G.Adj x y) : L B x y = 0 := by
    obtain ⟨z,a,b⟩ := Diagonal.triangle h e
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj p.close.1,
      close_common p.close (fun _ => p.diag y),close_common p.close (fun _ => p.diag x),
      triangle_common h e a b,triangle_common h e.symm b a,sum_singleton,sum_singleton,
      p.close.1.apply z x]
    linarith only [p.triangle e a b]
  ext i j
  by_cases e : G.Adj i j
  · rw [half_edge _ e,c i j e,c j i e.symm,Matrix.zero_apply]
    norm_num
  · rw [half_off _ e,Matrix.zero_apply]

lemma thin_pair_shift (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) : entryPair B (L B) = 0 := by
  nth_rw 1 [← thin_half_fixed p]
  rw [dual_pair,half_dual,thin_edge_shift h p]
  simp [entryPair]

theorem thin_sandwich_diag (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) (i : V) :
    (A * B * A) i i = 0 := by
  rw [neighbor_sandwich]
  have s1 (x : V) (mx : x ∈ G.neighborFinset i) :
      (∑ y ∈ G.neighborFinset i, B x y) = ∑ y ∈ Diagonal.common G i x, B x y := by
    symm
    refine sum_subset inter_subset_left fun y my ny => thin_off_zero p fun hxy =>
      ny (Diagonal.mem_common.mpr ⟨by simpa using my,hxy⟩)
  have s2 (x : V) (mx : x ∈ G.neighborFinset i) (y : V) (my : y ∈ Diagonal.common G i x) :
      B x y = -B i x - B i y := by
    have hx : G.Adj i x := by simpa using mx
    obtain ⟨hy,hxy⟩ := Diagonal.mem_common.mp my
    have t := p.triangle hx hy hxy
    rw [p.close.1.apply i y] at t
    linarith only [t]
  have w1 : (∑ x ∈ G.neighborFinset i, ∑ _y ∈ Diagonal.common G i x, B i x) = 0 := by
    have r (x : V) (mx : x ∈ G.neighborFinset i) :
        (∑ _y ∈ Diagonal.common G i x, B i x) = B i x := by
      have hx : G.Adj i x := by simpa using mx
      rw [sum_const,Diagonal.card_common,h.of_adj _ _ hx,one_smul]
    rw [sum_congr rfl r,p.zero i]
  have w2 : (∑ x ∈ G.neighborFinset i, ∑ y ∈ Diagonal.common G i x, B i y) = 0 := by
    rw [third_sum h (B i) i,p.zero i]
  rw [sum_congr rfl fun x mx => (s1 x mx).trans (sum_congr rfl fun y my => s2 x mx y my)]
  simp only [sum_sub_distrib,sum_neg_distrib,w1,w2]
  norm_num

theorem thin_sandwich_edge (p : Thin G B) : M (A * B * A) = O B - B := by
  have t := opposite_parts (G := G) B
  rw [thin_half_fixed p,thin_zero_loads p,map_zero,map_zero,sub_zero,sandwich_apply] at t
  exact eq_sub_iff_add_eq.mpr t.symm

lemma thin_pair_sandwich (p : Thin G B) :
    entryPair B (A * B * A) = entryPair B (O B) - entryPair B B := by
  nth_rw 1 [← thin_half_fixed p]
  rw [dual_pair,half_dual,thin_sandwich_edge p,entry_sub_right]

theorem thin_shift_energy (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    entryPair (L B) (L B) = 22 * entryPair B B + 2 * entryPair B (O B) := by
  rw [centered_shift_square h p.close.1 (thin_zero_loads p),thin_pair_shift h p,
    thin_pair_sandwich p]
  ring

theorem thin_sandwich_norm (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    entryPair (A * B * A) (A * B * A) = 155 * entryPair B B + entryPair B (O B) := by
  have bj : B * J = 0 := by
    ext i j
    rw [loads_ones,thin_zero_loads p,Pi.zero_apply,Matrix.zero_apply]
  have jb : J * B = 0 := by
    have t := congrArg transpose bj
    rwa [transpose_mul,onesMatrix_transpose,p.close.1.eq,transpose_zero] at t
  have abj : ((12 : ℚ) • B - A * B) * J = 0 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,bj,smul_zero,Matrix.mul_zero,sub_self]
  have step1 : entryPair (A * B * A) (A * B * A) = entryPair B ((A * A) * B * (A * A)) := by
    rw [entry_right,entry_left,adjMatrix_transpose,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_assoc,← Matrix.mul_assoc A A]
  have step2 : (A * A) * B * (A * A) = (156 : ℚ) • B - (12 : ℚ) • L B + A * B * A := by
    rw [adjMatrix_sq_rat h,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.smul_mul,jb,smul_zero,add_zero,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_smul,abj,smul_zero,add_zero,Matrix.sub_mul,Matrix.smul_mul,
      shift_apply]
    module
  rw [step1,step2,entry_add_right,entry_sub_right,entry_smul_right,entry_smul_right,
    thin_pair_shift h p,thin_pair_sandwich p]
  ring

theorem thin_nonedge_norm (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    entryPair (A * B * A - M (A * B * A)) (A * B * A - M (A * B * A)) =
      154 * entryPair B B + 3 * entryPair B (O B) - entryPair (O B) (O B) := by
  have hm : M ∘ₗ M = M := LinearMap.ext fun X => half_fixed (half_symm X) fun _ _ e => half_off X e
  have cross : entryPair (A * B * A) (M (A * B * A)) =
      entryPair (M (A * B * A)) (M (A * B * A)) := by
    nth_rw 1 [← LinearMap.congr_fun hm (A * B * A)]
    rw [LinearMap.comp_apply,← half_dual (G := G),← dual_pair,half_dual]
  have e2 : entryPair (M (A * B * A)) (M (A * B * A)) =
      entryPair (O B) (O B) - 2 * entryPair B (O B) + entryPair B B := by
    rw [thin_sandwich_edge p,entry_sub,entry_sub_right,entry_sub_right,entry_comm (O B) B]
    ring
  rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm (M (A * B * A)) (A * B * A),cross,
    thin_sandwich_norm h p,e2]
  ring

lemma sign_edgeHalf_zero (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : P (M X) = 0 := by
  ext i j
  by_cases m : j ∈ Diagonal.across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h m
    have n1 : ¬ G.Adj i j := q.missing h
    have n2 : ¬ G.Adj j i := fun e => n1 e.symm
    have n3 : ¬ G.Adj u v := q.rot.missing h
    have n4 : ¬ G.Adj v u := fun e => n3 e.symm
    rw [sign_circuit h _ q,half_off _ n1,half_off _ n2,half_off _ n3,half_off _ n4,
      Matrix.zero_apply]
    norm_num
  · rw [sign_apply,ite_eq_right m,Matrix.zero_apply]

theorem thin_sign_sandwich_bound (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    entryPair (P (A * B * A)) (P (A * B * A)) ≤
      154 * entryPair B B + 3 * entryPair B (O B) - entryPair (O B) (O B) := by
  have pp : P ∘ₗ P = P := LinearMap.ext fun X => (sign_proj h).map_id _ ((sign_proj h).map_mem X)
  have pd : dualMap (P) = P := dual_unique (sign_dual h)
  have eqp : P (A * B * A) = P (A * B * A - M (A * B * A)) := by
    rw [map_sub,sign_edgeHalf_zero h,sub_zero]
  rw [eqp,← thin_nonedge_norm h p]
  exact projection_shrinks pp pd _

theorem thin_operator_factorization (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    entryPair (P (A * B * A)) (P (A * B * A)) ≤
      entryPair B (((11 : ℚ) • Θ + Θ ∘ₗ O ∘ₗ Θ) (((14 : ℚ) • Θ - Θ ∘ₗ O ∘ₗ Θ) B)) := by
  have fb : Θ B = B := thin_fixed h p
  have sh := projection_shrinks (thin_twice h) thin_dual (O B)
  have m1 (X Y : Matrix V V ℚ) : entryPair (Θ X) Y = entryPair X (Θ Y) := by
    rw [dual_pair,thin_dual]
  have m2 (X Y : Matrix V V ℚ) : entryPair (O X) Y = entryPair X (O Y) := by
    rw [dual_pair,opposite_dual]
  have r1 : entryPair B (Θ (O B)) = entryPair B (O B) := by rw [← m1,fb]
  have r2 : entryPair B (Θ (O (Θ (O B)))) = entryPair (Θ (O B)) (Θ (O B)) := by
    rw [← m1,fb,← m2]
    nth_rw 1 [← LinearMap.congr_fun (thin_twice h) (O B)]
    rw [LinearMap.comp_apply,← m1]
  have rhs : entryPair B (((11 : ℚ) • Θ + Θ ∘ₗ O ∘ₗ Θ) (((14 : ℚ) • Θ - Θ ∘ₗ O ∘ₗ Θ) B)) =
      154 * entryPair B B + 3 * entryPair B (O B) - entryPair (Θ (O B)) (Θ (O B)) := by
    have th2 (X : Matrix V V ℚ) : Θ (Θ X) = Θ X := LinearMap.congr_fun (thin_twice h) X
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      fb,map_sub,map_smul,th2,entry_add_right,entry_sub_right,entry_smul_right,r1,r2]
    ring
  rw [rhs]
  linarith only [thin_sign_sandwich_bound h p,sh]

def thinSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) :=
  LinearMap.range (thinProjection G)

lemma thin_isProj (h : G.IsSRGWith 99 14 1 2) : LinearMap.IsProj (thinSpace G) (Θ) := by
  constructor
  · intro X; exact ⟨X,rfl⟩
  · rintro _ ⟨X,rfl⟩; exact LinearMap.congr_fun (thin_twice h) X

theorem thinSpace_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (thinSpace G) = 364 := by
  have t := (thin_isProj h).trace
  rw [thin_trace h] at t
  exact_mod_cast t.symm

lemma edgeKernel_le_thinSpace (h : G.IsSRGWith 99 14 1 2) : edgeKernel G ≤ thinSpace G := by
  intro X p
  exact ⟨X,thin_fixed h (kernel_thin h p)⟩

noncomputable def thinComplement (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (Matrix V V ℚ) :=
  (Classical.choose (Submodule.exists_isCompl
    ((edgeKernel G).comap (thinSpace G).subtype))).map (thinSpace G).subtype

noncomputable def thinPositive (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (Matrix V V ℚ) :=
  (thinComplement G).map (thinSource G)

lemma thinComplement_le : thinComplement G ≤ thinSpace G := by
  rintro _ ⟨X,_,rfl⟩
  exact X.property

lemma thinComplement_disjoint :
    edgeKernel G ⊓ thinComplement G = ⊥ := by
  have hc := Classical.choose_spec (Submodule.exists_isCompl
    ((edgeKernel G).comap (thinSpace G).subtype))
  rw [eq_bot_iff]
  rintro X ⟨hk,⟨Y,hy,rfl⟩⟩
  have hY : Y ∈ (edgeKernel G).comap (thinSpace G).subtype ⊓
      Classical.choose (Submodule.exists_isCompl ((edgeKernel G).comap (thinSpace G).subtype)) :=
    ⟨hk,hy⟩
  rw [hc.inf_eq_bot,Submodule.mem_bot] at hY
  change Y.val = 0
  rw [hY]
  rfl

lemma thinComplement_dim (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (thinComplement G) + Module.finrank ℚ (edgeKernel G) = 364 := by
  set K := (edgeKernel G).comap (thinSpace G).subtype
  set W := Classical.choose (Submodule.exists_isCompl K)
  have hc : IsCompl K W := Classical.choose_spec (Submodule.exists_isCompl K)
  have sup := Submodule.finrank_sup_add_finrank_inf_eq K W
  rw [hc.sup_eq_top,hc.inf_eq_bot,finrank_top,finrank_bot,add_zero,thinSpace_dimension h] at sup
  have eK : K.map (thinSpace G).subtype = edgeKernel G := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,hX,rfl⟩; exact hX
    · intro X hX; exact ⟨⟨X,edgeKernel_le_thinSpace h hX⟩,hX,rfl⟩
  have map_sub (S : Submodule ℚ (thinSpace G)) :
      Module.finrank ℚ (S.map (thinSpace G).subtype) = Module.finrank ℚ S := by
    have r := restrict_rank S (thinSpace G).subtype
    rw [Submodule.ker_subtype,inf_bot_eq,finrank_bot,add_zero] at r
    exact r
  have rK : Module.finrank ℚ K = Module.finrank ℚ (edgeKernel G) := by
    rw [← eK,map_sub K]
  have rW : Module.finrank ℚ (thinComplement G) = Module.finrank ℚ W := map_sub W
  omega

lemma thinSource_centered (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    Sₜ B ∈ centeredSigns G := by
  have e : Sₜ B = boundary G (edgeSection G B) := by
    change boundary G (edgeSection G (Θ B)) = _
    rw [thin_fixed h p]
  rw [e]
  exact ⟨boundary_signs h _,boundary_loads h p⟩

lemma thinSource_shift (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) : L (Sₜ B) = -L B := by
  have e : Sₜ B = boundary G (edgeSection G B) := by
    change boundary G (edgeSection G (Θ B)) = _
    rw [thin_fixed h p]
  have s := congrArg L (source_split h p)
  rw [source_mixed h p,map_add] at s
  rw [e]
  exact eq_neg_of_add_eq_zero_left s.symm

theorem thinSource_energy (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    entryPair (Sₜ B) (K₀ (Sₜ B)) = (1/49 : ℚ) * entryPair (L B) (L B) := by
  rw [squareOp_energy h,(centeredSign_proj h).map_id _ (thinSource_centered h p),
    thinSource_shift h p,← neg_one_smul ℚ (L B),entry_smul,entry_smul_right]
  ring

theorem thinSource_energy_opposite (h : G.IsSRGWith 99 14 1 2) (p : Thin G B) :
    entryPair (Sₜ B) (K₀ (Sₜ B)) = (2/49 : ℚ) * (11 * entryPair B B + entryPair B (O B)) := by
  rw [thinSource_energy h p,thin_shift_energy h p]
  ring

lemma thinPositive_pos (h : G.IsSRGWith 99 14 1 2) :
    ∀ X ∈ thinPositive G, X ≠ 0 → 0 < entryPair X (K₀ X) := by
  rintro _ ⟨B,hB,rfl⟩ n
  have mB : B ∈ thinSpace G := thinComplement_le hB
  obtain ⟨Y,rfl⟩ := mB
  have p : Thin G (Θ Y) := thin_mem h Y
  refine lt_of_le_of_ne (squareOp_nonneg h _) fun z => n ?_
  rw [thinSource_energy h p] at z
  have lz : L (Θ Y) = 0 := entry_zero (by linarith only [z])
  have ke : Θ Y ∈ edgeKernel G := ⟨p.close,lz⟩
  have bot : Θ Y ∈ edgeKernel G ⊓ thinComplement G := ⟨ke,hB⟩
  rw [thinComplement_disjoint,Submodule.mem_bot] at bot
  rw [bot,map_zero]

theorem thinPositive_dim (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (thinPositive G) + Module.finrank ℚ (edgeKernel G) = 364 := by
  have inj : thinComplement G ⊓ LinearMap.ker (Sₜ) = ⊥ := by
    rw [eq_bot_iff]
    intro B ⟨hB,hz⟩
    have hB' : B ∈ thinSpace G := thinComplement_le hB
    obtain ⟨Y,rfl⟩ := hB'
    have p : Thin G (Θ Y) := thin_mem h Y
    have sz : Sₜ (Θ Y) = 0 := hz
    have e : entryPair (Sₜ (Θ Y)) (K₀ (Sₜ (Θ Y))) = 0 := by rw [sz]; simp [entryPair]
    rw [thinSource_energy h p] at e
    have lz : L (Θ Y) = 0 := entry_zero (by linarith only [e])
    have bot : Θ Y ∈ edgeKernel G ⊓ thinComplement G := ⟨⟨p.close,lz⟩,hB⟩
    rwa [thinComplement_disjoint] at bot
  have r := restrict_rank (thinComplement G) (Sₜ)
  rw [inj,finrank_bot,add_zero] at r
  change Module.finrank ℚ (thinPositive G) = Module.finrank ℚ (thinComplement G) at r
  rw [r]
  exact thinComplement_dim h

noncomputable def thinSchur (h : G.IsSRGWith 99 14 1 2) : Module.End ℚ (Matrix V V ℚ) :=
  schurComplement (squareOp_dual h) (thinPositive G)

theorem thinSchur_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (thinSchur h)) + Module.finrank ℚ (squareSpace G) + 364 =
      1981 + Module.finrank ℚ (edgeKernel G) := by
  have a := schur_rank_eq (squareOp_dual h) (squareOp_nonneg h) (thinPositive G) (thinPositive_pos h)
  have b := squareOp_rank h
  have c := thinPositive_dim h
  change Module.finrank ℚ (LinearMap.range (K₀)) =
    Module.finrank ℚ (thinPositive G) + Module.finrank ℚ (LinearMap.range (thinSchur h)) at a
  omega

theorem thinSchur_rank_le (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (thinSchur h)) + Module.finrank ℚ (squareSpace G) ≤ 1627 := by
  have a := thinSchur_rank h
  have k := edge_ten h
  omega

theorem thinSchur_quad_upper (h : G.IsSRGWith 99 14 1 2) (z : ℚ) :
    2 * z * tr (thinSchur h) - tr (thinSchur h ∘ₗ thinSchur h) ≤
      z^2 * (1627 - Module.finrank ℚ (squareSpace G)) := by
  have q := quad_rank_bound (thinSchur h) (schur_dual (squareOp_dual h) (thinPositive G)) z
  have b : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) ≤
      1627 - Module.finrank ℚ (squareSpace G) := by
    have c : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) +
        Module.finrank ℚ (squareSpace G) ≤ 1627 := by exact_mod_cast thinSchur_rank_le h
    linarith only [c]
  exact q.trans (mul_le_mul_of_nonneg_left b (sq_nonneg z))

theorem thinSchur_cubic_upper (h : G.IsSRGWith 99 14 1 2) (a : ℚ) :
    (1 + 2 * a) * tr (thinSchur h) - (a^2 + 2 * a) * tr (thinSchur h ∘ₗ thinSchur h) +
      a^2 * tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) ≤
      1627 - Module.finrank ℚ (squareSpace G) := by
  have c := cubic_rank_bound (thinSchur h) (schur_dual (squareOp_dual h) (thinPositive G))
    (fun X => (schur_le (squareOp_dual h) (squareOp_nonneg h) (thinPositive G)
      (thinPositive_pos h) X).trans (squareOp_le_one h X)) a
  have b : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) ≤
      1627 - Module.finrank ℚ (squareSpace G) := by
    have d : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) +
        Module.finrank ℚ (squareSpace G) ≤ 1627 := by exact_mod_cast thinSchur_rank_le h
    linarith only [d]
  exact c.trans b

theorem thinSchur_quartic_upper (h : G.IsSRGWith 99 14 1 2) (a b : ℚ) :
    2 * a * tr (thinSchur h) - (a^2 - 2 * b) * tr (thinSchur h ∘ₗ thinSchur h) -
      2 * a * b * tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) -
      b^2 * tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) ≤
      1627 - Module.finrank ℚ (squareSpace G) := by
  have c := quartic_rank_bound (thinSchur h) (schur_dual (squareOp_dual h) (thinPositive G)) a b
  have u : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) ≤
      1627 - Module.finrank ℚ (squareSpace G) := by
    have d : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) +
        Module.finrank ℚ (squareSpace G) ≤ 1627 := by exact_mod_cast thinSchur_rank_le h
    linarith only [d]
  exact c.trans u

theorem thinSchur_quintic_upper (h : G.IsSRGWith 99 14 1 2) (a b : ℚ) :
    (1 + 2 * a) * tr (thinSchur h) - (a^2 + 2 * a - 2 * b) * tr (thinSchur h ∘ₗ thinSchur h) -
      (2 * a * b - a^2 + 2 * b) * tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) -
      (b^2 - 2 * a * b) * tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) +
      b^2 * tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) ≤
      1627 - Module.finrank ℚ (squareSpace G) := by
  have c := quintic_rank_bound (thinSchur h) (schur_dual (squareOp_dual h) (thinPositive G))
    (fun X => (schur_le (squareOp_dual h) (squareOp_nonneg h) (thinPositive G)
      (thinPositive_pos h) X).trans (squareOp_le_one h X)) a b
  have u : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) ≤
      1627 - Module.finrank ℚ (squareSpace G) := by
    have d : (Module.finrank ℚ (LinearMap.range (thinSchur h)) : ℚ) +
        Module.finrank ℚ (squareSpace G) ≤ 1627 := by exact_mod_cast thinSchur_rank_le h
    linarith only [d]
  exact c.trans u

theorem schur_target_617 (h : G.IsSRGWith 99 14 1 2)
    (h1 : 769 ≤ tr (thinSchur h)) (h2 : tr (thinSchur h ∘ₗ thinSchur h) ≤ 586) :
    Module.finrank ℚ (squareSpace G) ≤ 617 := by
  have t := thinSchur_quad_upper h (19/25)
  by_contra! e
  have k : (618 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,h1,h2,k]

theorem cubic_target_493 (h : G.IsSRGWith 99 14 1 2)
    (h1 : 770 ≤ tr (thinSchur h)) (h2 : tr (thinSchur h ∘ₗ thinSchur h) ≤ 586)
    (h3 : 493 ≤ tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h)) :
    Module.finrank ℚ (squareSpace G) ≤ 493 := by
  have t := thinSchur_cubic_upper h 2
  by_contra! e
  have k : (494 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,h1,h2,h3,k]

theorem quartic_target_426 (h : G.IsSRGWith 99 14 1 2)
    (h1 : 770 ≤ tr (thinSchur h)) (h2 : tr (thinSchur h ∘ₗ thinSchur h) ≤ 586)
    (h3 : 493 ≤ tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h))
    (h4 : tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) ≤ 435) :
    Module.finrank ℚ (squareSpace G) ≤ 426 := by
  have t := thinSchur_quartic_upper h (39/10) (-31/10)
  by_contra! e
  have k : (427 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,h1,h2,h3,h4,k]

theorem quartic_target_394 (h : G.IsSRGWith 99 14 1 2)
    (h1 : 770 ≤ tr (thinSchur h)) (h2 : tr (thinSchur h ∘ₗ thinSchur h) ≤ 586)
    (h3 : 493 ≤ tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h))
    (h4 : tr (thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h ∘ₗ thinSchur h) ≤ 432) :
    Module.finrank ℚ (squareSpace G) ≤ 394 := by
  have t := thinSchur_quartic_upper h (43/10) (-18/5)
  by_contra! e
  have k : (395 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,h1,h2,h3,h4,k]

theorem degree2_thin_barrier (z : ℚ) :
    2 * z * (875 - 105) - (658 - 105^2 / 354) ≤ z^2 * (1627 - 681) := by
  have q := quad_bound_ceiling (s1 := 875 - 105) (s2 := 658 - 105^2 / 354) (by norm_num) z
  have c : (875 - 105 : ℚ)^2 / (658 - 105^2 / 354) ≤ 1627 - 681 := by norm_num
  have m := mul_le_mul_of_nonneg_left c (sq_nonneg z)
  linarith only [q,m]

end Conway99.Correspondence
