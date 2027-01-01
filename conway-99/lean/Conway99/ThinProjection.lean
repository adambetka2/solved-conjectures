module

public import Conway99.EntryTrace
public import Conway99.BalancedTriangles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "L" => shift G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def edgeHalf (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) where
  toFun X := Matrix.of fun i j => if G.Adj i j then (X i j + X j i) / 2 else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply,RingHom.id_apply,Matrix.smul_apply,smul_eq_mul]
    split <;> ring

local notation "M" => edgeHalf G

omit [Fintype V] [DecidableEq V] in
lemma half_edge (X : Matrix V V ℚ) (e : G.Adj i j) : M X i j = (X i j + X j i) / 2 := ite_eq_left e

omit [Fintype V] [DecidableEq V] in
lemma half_off (X : Matrix V V ℚ) (e : ¬ G.Adj i j) : M X i j = 0 := ite_eq_right e

omit [Fintype V] [DecidableEq V] in
lemma half_symm (X : Matrix V V ℚ) : (M X).IsSymm := by
  ext i j
  by_cases e : G.Adj i j
  · rw [transpose_apply,half_edge X e,half_edge X e.symm]; ring
  rw [transpose_apply,half_off X e,half_off X fun k => e k.symm]

omit [Fintype V] [DecidableEq V] in
lemma half_fixed (s : X.IsSymm) (p : ∀ ⦃i j⦄, ¬ G.Adj i j → X i j = 0) : M X = X := by
  ext i j
  by_cases e : G.Adj i j
  · rw [half_edge X e,s.apply i j]; ring
  rw [half_off X e,p e]

omit [Fintype V] [DecidableEq V] in
lemma half_close (X : Matrix V V ℚ) : M X ∈ closeSpace G :=
  ⟨half_symm X,fun _ _ _ e => half_off X e⟩

omit [Fintype V] [DecidableEq V] in
lemma half_diag (X : Matrix V V ℚ) (i : V) : M X i i = 0 := half_off X (G.loopless.irrefl i)

lemma half_dual : dualMap (M) = M := by
  refine dual_unique fun X Y => ?_
  have a : entryPair (M X) Y = ∑ i, ∑ j, (if G.Adj i j then X i j * Y i j / 2 else 0) +
      ∑ i, ∑ j, (if G.Adj i j then X j i * Y i j / 2 else 0) := by
    simp only [entryPair,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [half_edge X e,ite_eq_left e,ite_eq_left e]; ring
    rw [half_off X e,ite_eq_right e,ite_eq_right e]; ring
  have b : entryPair X (M Y) = ∑ i, ∑ j, (if G.Adj i j then X i j * Y i j / 2 else 0) +
      ∑ i, ∑ j, (if G.Adj i j then X i j * Y j i / 2 else 0) := by
    simp only [entryPair,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [half_edge Y e,ite_eq_left e,ite_eq_left e]; ring
    rw [half_off Y e,ite_eq_right e,ite_eq_right e]; ring
  rw [a,b,sum_comm (f := fun i j => if G.Adj i j then X j i * Y i j / 2 else 0)]
  simp only [G.adj_comm]

omit [DecidableEq V] in
lemma entry_product (X Y : Matrix V V ℚ) : entryPair X Y = (Xᵀ * Y).trace := by
  simp only [entryPair,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rw [sum_comm]

omit [DecidableEq V] in
lemma entry_left (B X Y : Matrix V V ℚ) : entryPair (B * X) Y = entryPair X (Bᵀ * Y) := by
  rw [entry_product,entry_product,transpose_mul,Matrix.mul_assoc]

omit [DecidableEq V] in
lemma entry_right (B X Y : Matrix V V ℚ) : entryPair (X * B) Y = entryPair X (Y * Bᵀ) := by
  rw [entry_product,entry_product,transpose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

lemma shift_dual_map : dualMap (L) = L := by
  refine dual_unique fun X Y => ?_
  rw [shift_apply,shift_apply,entry_add,entry_add,entry_add_right,entry_add_right,entry_left,
    entry_right,adjMatrix_transpose]

def sandwich (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  LinearMap.mulLeft ℚ (G.adjMatrix ℚ) ∘ₗ LinearMap.mulRight ℚ (G.adjMatrix ℚ)

lemma sandwich_apply (X : Matrix V V ℚ) : sandwich G X = A * X * A := (Matrix.mul_assoc _ _ _).symm

lemma sandwich_dual : dualMap (sandwich G) = sandwich G := by
  refine dual_unique fun X Y => ?_
  rw [sandwich_apply,sandwich_apply,entry_right,entry_left,adjMatrix_transpose,Matrix.mul_assoc]

omit [DecidableEq V] in
lemma endpoint_loads (f : V → ℚ) (s : X.IsSymm) : entryPair (endpoints V f) X = 2 * (f ⬝ᵥ ℓ X) := by
  have a : (∑ i, ∑ j, f j * X i j) = ∑ i, ∑ j, f i * X i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [s.apply i j]
  change (∑ i, ∑ j, (f i + f j) * X i j) = _
  simp only [add_mul,sum_add_distrib,a,dotProduct,loads_apply,← mul_sum]
  ring

def trim (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  edgeHalf G - (1/3 : ℚ) • (edgeHalf G ∘ₗ shift G ∘ₗ edgeHalf G)

local notation "Q" => trim G

lemma trim_apply (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    Q X x y = M X x y - (M X x y + M X y z + M X x z) / 3 := by
  have s := half_symm (G := G) X
  have t : L (M X) x y = M X y z + M X x z + M X x y := by
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj s,
      close_step h (half_close X) e a b,close_step h (half_close X) e.symm b a,half_diag,half_diag]
    ring
  have r : (L (M X)).IsSymm := shift_symm (G := G) s
  rw [trim,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    Matrix.sub_apply,Matrix.smul_apply,half_edge (L (M X)) e,r.apply x y,t,smul_eq_mul]
  ring

omit [DecidableEq V] in
lemma trim_off (X : Matrix V V ℚ) (e : ¬ G.Adj i j) : Q X i j = 0 := by
  rw [trim,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Matrix.sub_apply,Matrix.smul_apply,half_off _ e,half_off _ e,smul_zero,sub_zero]

omit [DecidableEq V] in
lemma trim_symm (X : Matrix V V ℚ) : (Q X).IsSymm := by
  rw [trim,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  exact (half_symm X).sub ((half_symm _).smul _)

lemma trim_dual : dualMap (Q) = Q := by
  refine dual_unique fun X Y => ?_
  have m (X Y : Matrix V V ℚ) : entryPair (M X) Y = entryPair X (M Y) := by rw [dual_pair,half_dual]
  have l (X Y : Matrix V V ℚ) : entryPair (L X) Y = entryPair X (L Y) := by
    rw [dual_pair,shift_dual_map]
  simp only [trim,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,entry_sub,entry_smul,
    entry_sub_right,entry_smul_right,m,l]

lemma trim_triangle (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) : Q X x y + Q X y z + Q X z x = 0 := by
  have s := half_symm (G := G) X
  rw [trim_apply h X e a b,trim_apply h X b e.symm a.symm,trim_apply h X a.symm b.symm e,
    s.apply y x,s.apply x z,s.apply y z]
  ring

lemma trim_fixed (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm)
    (p : ∀ ⦃i j⦄, ¬ G.Adj i j → X i j = 0)
    (t : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → X i j + X j k + X k i = 0) : Q X = X := by
  ext i j
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    rw [trim_apply h X e a b,half_fixed s p,s.apply k i,t e a b]
    ring
  rw [trim_off X e,p e]

lemma trim_twice (h : G.IsSRGWith 99 14 1 2) : Q ∘ₗ Q = Q :=
  LinearMap.ext fun X => trim_fixed h (trim_symm X) (fun _ _ e => trim_off X e)
    fun _ _ _ e a b => trim_triangle h X e a b

omit [DecidableEq V] in
lemma trim_half : Q ∘ₗ M = Q := by
  have m : (M) ∘ₗ (M) = M := LinearMap.ext fun X => half_fixed (half_symm X) fun _ _ e => half_off X e
  rw [trim,LinearMap.sub_comp,LinearMap.smul_comp,LinearMap.comp_assoc,LinearMap.comp_assoc,m]

lemma trim_endpoints (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    Q (endpoints V g) x y = (g x + g y - 2 * g z) / 3 := by
  have t {i j : V} (e : G.Adj i j) : M (endpoints V g) i j = g i + g j := by
    rw [half_edge _ e]
    change (g i + g j + (g j + g i)) / 2 = _
    ring
  rw [trim_apply h _ e a b,t e,t a,t b]
  ring

lemma trim_total (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : (∑ i, ℓ (Q X) i) = 0 := by
  have a := endpoint_loads (fun _ => (1 : ℚ)) (trim_symm (G := G) X)
  have b : Q (endpoints V fun _ => 1) = 0 := by
    ext i j
    by_cases e : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
      rw [trim_endpoints h _ e a b,Matrix.zero_apply]
      norm_num
    rw [trim_off _ e,Matrix.zero_apply]
  rw [entry_comm,dual_pair,trim_dual,b] at a
  have z : entryPair X (0 : Matrix V V ℚ) = 0 := by simp [entryPair]
  rw [z] at a
  simp only [dotProduct,one_mul] at a
  linarith only [a]

lemma third_sum (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) (x : V) :
    (∑ y ∈ G.neighborFinset x, ∑ z ∈ Diagonal.common G x y, g z) = ∑ z ∈ G.neighborFinset x, g z := by
  rw [sum_comm' (t' := G.neighborFinset x) (s' := fun z => Diagonal.common G x z)]
  · refine sum_congr rfl fun z m => ?_
    rw [sum_const,Diagonal.card_common,h.of_adj _ _ (by simpa using m),one_smul]
  intro y z
  simp only [_root_.SimpleGraph.mem_neighborFinset,Diagonal.mem_common]
  exact ⟨fun p => ⟨⟨p.1,p.2.2.symm⟩,p.2.1⟩,fun p => ⟨p.1.1,p.2,p.1.2.symm⟩⟩

lemma trim_load (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) :
    ℓ (Q (endpoints V g)) = (1/3 : ℚ) • ((14 : ℚ) • g - A *ᵥ g) := by
  funext x
  have t (y : V) (m : y ∈ G.neighborFinset x) : Q (endpoints V g) x y =
      (g x + g y - 2 * ∑ z ∈ Diagonal.common G x y, g z) / 3 := by
    have e : G.Adj x y := by simpa using m
    obtain ⟨z,a,b⟩ := Diagonal.triangle h e
    rw [trim_endpoints h g e a b,triangle_common h e a b,sum_singleton]
  have s : (∑ y, Q (endpoints V g) x y) = ∑ y ∈ G.neighborFinset x, Q (endpoints V g) x y :=
    (sum_subset (subset_univ _) fun y _ n => trim_off _ (by simpa using n)).symm
  rw [loads_apply,s,sum_congr rfl t,← sum_div,sum_sub_distrib,sum_add_distrib,← mul_sum,third_sum h,
    sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,Pi.smul_apply,Pi.sub_apply,
    Pi.smul_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply]
  simp only [nsmul_eq_mul,smul_eq_mul]
  norm_num
  ring

def starInverse (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (3/11 : ℚ) • projE G + (1/6 : ℚ) • projF G

local notation "q" => starInverse G

lemma star_resolvent (h : G.IsSRGWith 99 14 1 2) :
    (1/3 : ℚ) • ((14 : ℚ) • q - A * q) = projE G + projF G := by
  rw [starInverse,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,adjMatrix_mul_projE h,
    adjMatrix_mul_projF h]
  module

omit [Fintype V] in
lemma star_transpose : (q)ᵀ = q := by
  rw [starInverse,transpose_add,transpose_smul,transpose_smul,projE_transpose,projF_transpose]

def starPart (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  (trim G ∘ₗ endpoints V) ∘ₗ ((starInverse G).mulVecLin ∘ₗ loads V ∘ₗ trim G)

def thinProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  trim G - starPart G

local notation "Θ" => thinProjection G

lemma star_part_apply (X : Matrix V V ℚ) :
    starPart G X = Q (endpoints V (q *ᵥ ℓ (Q X))) := rfl

lemma thin_apply (X : Matrix V V ℚ) :
    Θ X = Q X - Q (endpoints V (q *ᵥ ℓ (Q X))) := rfl

lemma star_dual : dualMap (starPart G) = starPart G := by
  refine dual_unique fun X Y => ?_
  have t (X Y : Matrix V V ℚ) : entryPair (Q X) Y = entryPair X (Q Y) := by rw [dual_pair,trim_dual]
  rw [star_part_apply,star_part_apply,t,endpoint_loads _ (trim_symm Y),← t,entry_comm (Q X),
    endpoint_loads _ (trim_symm X),dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,star_transpose]

lemma thin_dual : dualMap (Θ) = Θ := by
  refine dual_unique fun X Y => ?_
  have t (X Y : Matrix V V ℚ) : entryPair (Q X) Y = entryPair X (Q Y) := by rw [dual_pair,trim_dual]
  have s (X Y : Matrix V V ℚ) : entryPair (starPart G X) Y = entryPair X (starPart G Y) := by
    rw [dual_pair,star_dual]
  simp only [thinProjection,LinearMap.sub_apply,entry_sub,entry_sub_right,t,s]

lemma thin_loads (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : ℓ (Θ X) = 0 := by
  have r := trim_total h X
  set v := ℓ (Q X) with hv
  have e : (1/3 : ℚ) • ((14 : ℚ) • q *ᵥ v - A *ᵥ (q *ᵥ v)) = (projE G + projF G) *ᵥ v := by
    rw [← star_resolvent h,smul_mulVec,sub_mulVec,smul_mulVec,mulVec_mulVec]
  have f : projOne V *ᵥ v = 0 := by
    funext i
    rw [projOne,smul_mulVec,Pi.smul_apply]
    change (1/99 : ℚ) • ∑ j, (1 : ℚ) * v j = 0
    simp only [one_mul,r,smul_zero]
  have g : (projE G + projF G) *ᵥ v = v := by
    have a := congrArg (fun B => B *ᵥ v) (projOne_add_projE_add_projF (G := G))
    rw [add_assoc,add_mulVec,f,zero_add,one_mulVec] at a
    exact a
  rw [thin_apply,map_sub,trim_load h,e,g,← hv,sub_self]

lemma thin_symm (X : Matrix V V ℚ) : (Θ X).IsSymm := (trim_symm _).sub (trim_symm _)

lemma thin_off (X : Matrix V V ℚ) (e : ¬ G.Adj i j) : Θ X i j = 0 := by
  rw [thin_apply,Matrix.sub_apply,trim_off _ e,trim_off _ e,sub_zero]

lemma thin_triangle (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) : Θ X x y + Θ X y z + Θ X z x = 0 := by
  simp only [thin_apply,Matrix.sub_apply]
  linarith only [trim_triangle h X e a b,trim_triangle h (endpoints V (q *ᵥ ℓ (Q X))) e a b]

lemma thin_mem (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : Thin G (Θ X) := by
  refine ⟨⟨thin_symm X,fun _ _ _ e => thin_off X e⟩,fun i => thin_off X (G.loopless.irrefl i),
    fun i => ?_,fun _ _ _ e a b => thin_triangle h X e a b⟩
  rw [sum_subset (subset_univ _) fun j _ n => thin_off X (by simpa using n),← loads_apply,
    thin_loads h,Pi.zero_apply]

lemma thin_fixed (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) : Θ X = X := by
  have o : ∀ ⦃i j⦄, ¬ G.Adj i j → X i j = 0 := fun i j e => by
    by_cases d : i = j
    · exact d ▸ p.diag i
    exact p.close.2 d e
  have t : Q X = X := trim_fixed h p.close.1 o fun _ _ _ e a b => p.triangle e a b
  have l : ℓ X = 0 := by
    funext i
    rw [loads_apply,← sum_subset (subset_univ (G.neighborFinset i)) fun j _ n => o (by simpa using n),
      p.zero i,Pi.zero_apply]
  rw [thin_apply,t,l,mulVec_zero,map_zero,map_zero,sub_zero]

lemma thin_twice (h : G.IsSRGWith 99 14 1 2) : Θ ∘ₗ Θ = Θ :=
  LinearMap.ext fun X => thin_fixed h (thin_mem h X)

lemma thin_trim (h : G.IsSRGWith 99 14 1 2) : Θ ∘ₗ Q = Θ := by
  apply LinearMap.ext; intro X
  have t := LinearMap.congr_fun (trim_twice h) X
  rw [LinearMap.comp_apply] at t
  rw [LinearMap.comp_apply,thin_apply,thin_apply,t]

lemma trim_thin (h : G.IsSRGWith 99 14 1 2) : Q ∘ₗ Θ = Θ := by
  have t := congrArg dualMap (thin_trim h)
  rwa [dual_comp,trim_dual,thin_dual] at t

lemma half_thin (X : Matrix V V ℚ) : M (Θ X) = Θ X :=
  half_fixed (thin_symm X) fun _ _ e => thin_off X e

lemma trim_trace (h : G.IsSRGWith 99 14 1 2) : tr (Q) = 462 := by
  have t (i j : V) : Q (Matrix.single i j 1) i j = (if G.Adj i j then 1 else 0) / 3 := by
    by_cases e : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
      rw [trim_apply h _ e a b,half_edge _ e,half_edge _ a,half_edge _ b,ite_eq_left e]
      simp [e.ne,e.ne.symm,a.ne,b.ne]
      norm_num
    rw [trim_off _ e,ite_eq_right e,zero_div]
  have s (i : V) : (∑ j, Q (Matrix.single i j 1) i j) = 14/3 := by
    simp only [t,← sum_div,sum_boole,← _root_.SimpleGraph.neighborFinset_eq_filter,
      _root_.SimpleGraph.card_neighborFinset_eq_degree]
    rw [h.regular]
    norm_num
  rw [trace_entries,sum_congr rfl fun x _ => s x,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

lemma star_trace (h : G.IsSRGWith 99 14 1 2) : tr (starPart G) = 98 := by
  have t : ((starInverse G).mulVecLin ∘ₗ loads V ∘ₗ trim G) ∘ₗ (trim G ∘ₗ endpoints V) =
      (q * ((1/3 : ℚ) • ((14 : ℚ) • (1 : Matrix V V ℚ) - A))).mulVecLin := by
    apply LinearMap.ext
    intro g
    have r := LinearMap.congr_fun (trim_twice h) (endpoints V g)
    change q *ᵥ ℓ (Q (Q (endpoints V g))) = _
    rw [show Q (Q (endpoints V g)) = Q (endpoints V g) from r,trim_load h,mulVecLin_apply,
      ← mulVec_mulVec,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec]
  have s : (q * ((1/3 : ℚ) • ((14 : ℚ) • (1 : Matrix V V ℚ) - A))).trace =
      ((1/3 : ℚ) • ((14 : ℚ) • q - A * q)).trace := by
    rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_smul,trace_sub,
      trace_mul_comm (q),← trace_sub,← trace_smul]
  rw [starPart,LinearMap.trace_comp_comm',t,Matrix.trace_mulVecLin_eq,s,star_resolvent h,trace_add,
    trace_projE h,trace_projF h]
  norm_num

theorem thin_trace (h : G.IsSRGWith 99 14 1 2) : tr (Θ) = 364 := by
  rw [thinProjection,map_sub,trim_trace h,star_trace h]
  norm_num

end Conway99.Correspondence
