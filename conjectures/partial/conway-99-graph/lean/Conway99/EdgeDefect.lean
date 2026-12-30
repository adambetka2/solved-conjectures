module

public import Conway99.EdgeLoads

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b c k r g : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "Q" => trim G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "N" => _root_.SimpleGraph.neighborFinset G

def edgeMark (i j z a : V) : ℚ :=
  1/3 * ((if a = i then 1 else 0) + (if a = j then 1 else 0)) - 2/3 * if a = z then 1 else 0

def hubDefect (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j z a : V) : ℚ :=
  2/3 * hubCount G i j a - 1/3 * hubCount G j z a - 1/3 * hubCount G i z a

def nearMark (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j z a : V) : ℚ :=
  1/3 * (G.adjMatrix ℚ a i + G.adjMatrix ℚ a j) - 2/3 * G.adjMatrix ℚ a z

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mark_sum [Fintype V] [DecidableEq V] (i j z : V) (f : V → ℚ) :
    (∑ a, edgeMark i j z a * f a) = 1/3 * (f i + f j) - 2/3 * f z := by
  simp only [edgeMark,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,mul_add]

lemma near_mark (i j z a : V) : (A *ᵥ edgeMark i j z) a = nearMark G i j z a := by
  have t := mark_sum i j z fun b => A a b
  rw [mulVec,dotProduct,nearMark,← t]
  exact sum_congr rfl fun b _ => mul_comm _ _

lemma near_again (h : G.IsSRGWith 99 14 1 2) (i j z a : V) :
    (A *ᵥ nearMark G i j z) a = 12 * edgeMark i j z a - nearMark G i j z a := by
  have e : A *ᵥ nearMark G i j z = (A * A) *ᵥ edgeMark i j z := by
    rw [← mulVec_mulVec]
    exact congrArg _ (funext fun b => (near_mark i j z b).symm)
  have o : (onesMatrix V *ᵥ edgeMark i j z) a = 0 := by
    have t := mark_sum i j z fun _ => 1
    simp only [mul_one] at t
    rw [mulVec,dotProduct]
    simp only [onesMatrix,Matrix.of_apply,one_mul]
    rw [t]; norm_num
  rw [e,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [o,near_mark]
  ring

lemma image_form (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (a : V) : ℓ (Q (O (Q (Matrix.single i j (1 : ℚ))))) a =
      (1/2 * (nearMark G i j z a + edgeMark i j z a) - hubDefect G i j z a) / 3 := by
  rw [image_loads h ij iz jz]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [edge_loads h ij iz jz,edge_loads h jz ij.symm iz.symm,edge_loads h iz ij jz.symm]
  unfold nearMark edgeMark hubDefect
  ring

lemma defect_total (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    (∑ a, hubDefect G i j z a) = 0 := by
  have t := trim_total h (O (Q (Matrix.single i j (1 : ℚ))))
  have s := mark_sum i j z fun _ => 1
  have d (b : V) : (∑ a, A a b) = 14 := by
    have e : (∑ a, A a b) = ∑ a, A b a := sum_congr rfl fun a _ => adj_flip_rat _ _
    rw [e]
    simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
    have q := h.regular b
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree] at q
    have f : #{w | G.Adj b w} = 14 := by
      rw [← q]
      congr 1
      ext w
      simp
    rw [f]
    norm_num
  have n : (∑ a, nearMark G i j z a) = 0 := by
    simp only [nearMark,sum_sub_distrib,← mul_sum,sum_add_distrib,d]
    norm_num
  simp only [mul_one] at s
  simp only [image_form h ij iz jz,← sum_div,sum_sub_distrib,← mul_sum,sum_add_distrib] at t
  rw [n,s] at t
  linarith only [t]

lemma edge_value (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    2/9 * (5/11 + ∑ a, (-5/22 * (nearMark G i j z a * hubDefect G i j z a) +
      1/6 * hubDefect G i j z a ^ 2)) ≤
        entryPair (starPart G (O (Q (Matrix.single i j 1))))
          (starPart G (O (Q (Matrix.single i j 1)))) := by
  let g : V → ℚ := edgeMark i j z
  let n : V → ℚ := nearMark G i j z
  let m : V → ℚ := hubDefect G i j z
  let q := ℓ (Q (O (Q (Matrix.single i j (1 : ℚ)))))
  have e : q = (1/3 : ℚ) • ((1/2 : ℚ) • (n + g) - m) := by
    funext a
    have t := image_form h ij iz jz a
    change q a = _ at t
    rw [t]
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    ring
  have ag : A *ᵥ g = n := funext fun a => near_mark i j z a
  have an : A *ᵥ n = (12 : ℚ) • g - n := funext fun a => near_again h i j z a
  have gf (f : V → ℚ) : g ⬝ᵥ f = 1/3 * (f i + f j) - 2/3 * f z := mark_sum i j z f
  have gm : g ⬝ᵥ m = 0 := by
    rw [gf]
    change 1/3 * (hubDefect G i j z i + hubDefect G i j z j) - 2/3 * hubDefect G i j z z = 0
    unfold hubDefect
    obtain ⟨a1,a2⟩ := hub_corner h ij iz jz
    obtain ⟨b1,b2⟩ := hub_corner h ij.symm jz iz
    obtain ⟨c1,c2⟩ := hub_corner h iz.symm jz.symm ij
    have a3 := (hub_corner h iz ij jz.symm).1
    have b3 := (hub_corner h jz ij.symm iz.symm).1
    have c3 := (hub_corner h jz.symm iz.symm ij.symm).1
    rw [hub_swap] at b1 c1 c3
    rw [a1,a2,a3,b1,b2,b3,c1,c2,c3]
    norm_num
  have gg : g ⬝ᵥ g = 2/3 := by
    rw [gf]
    simp only [g,edgeMark,ij.ne,ij.ne.symm,iz.ne,iz.ne.symm,jz.ne,jz.ne.symm,↓reduceIte]
    norm_num
  have gn : g ⬝ᵥ n = -2/3 := by
    rw [gf]
    simp only [n,nearMark,_root_.SimpleGraph.adjMatrix_apply,ij,ij.symm,iz,iz.symm,jz,jz.symm,
      G.loopless.irrefl,↓reduceIte]
    norm_num
  have sym (f k : V → ℚ) : (A *ᵥ f) ⬝ᵥ k = f ⬝ᵥ (A *ᵥ k) := by
    rw [dotProduct_mulVec,← mulVec_transpose,adjMatrix_transpose]
  have nn : n ⬝ᵥ n = 26/3 := by
    have t := sym g n
    rw [ag,an,dotProduct_sub,dotProduct_smul,gg,gn,smul_eq_mul] at t
    linarith only [t]
  have mz : (∑ a, m a) = 0 := defect_total h ij iz jz
  have qz : (∑ a, q a) = 0 := trim_total h _
  have low := positive_lower (G := G) h mz
  have nm : (A *ᵥ n) ⬝ᵥ m = -(n ⬝ᵥ m) := by
    rw [an,sub_dotProduct,smul_dotProduct,gm,smul_zero,zero_sub]
  have qq : q ⬝ᵥ q = 1/9 * (2 - n ⬝ᵥ m + m ⬝ᵥ m) := by
    rw [e]
    simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,add_dotProduct,
      dotProduct_add,smul_eq_mul]
    rw [dotProduct_comm n g,dotProduct_comm m n,dotProduct_comm m g,gm,gg,gn,nn]
    ring
  have aq : (A *ᵥ q) ⬝ᵥ q = 1/9 * ((A *ᵥ m) ⬝ᵥ m) := by
    have mn : (A *ᵥ m) ⬝ᵥ n = -(n ⬝ᵥ m) := by rw [sym,dotProduct_comm,nm]
    have mg : (A *ᵥ m) ⬝ᵥ g = n ⬝ᵥ m := by rw [sym,ag,dotProduct_comm]
    rw [e,mulVec_smul,mulVec_sub,mulVec_smul,mulVec_add,ag]
    simp only [smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,add_dotProduct,
      dotProduct_add,smul_eq_mul]
    rw [nm,mn,mg,dotProduct_comm n g,gn,nn]
    have h1 : (A *ᵥ n) ⬝ᵥ n = -50/3 := by
      rw [an,sub_dotProduct,smul_dotProduct,gn,nn,smul_eq_mul]; norm_num
    have h2 : (A *ᵥ n) ⬝ᵥ g = 26/3 := by
      rw [an,sub_dotProduct,smul_dotProduct,gg,dotProduct_comm n g,gn,smul_eq_mul]; norm_num
    rw [h1,h2]
    ring
  rw [star_value h]
  change _ ≤ 2 * ((starInverse G *ᵥ q) ⬝ᵥ q)
  rw [inverse_value qz,qq,aq]
  have s : (∑ a, (-5/22 * (nearMark G i j z a * hubDefect G i j z a) +
      1/6 * hubDefect G i j z a ^ 2)) = -5/22 * (n ⬝ᵥ m) + 1/6 * (m ⬝ᵥ m) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    simp only [dotProduct,sq]
    rfl
  rw [s]
  linarith only [low]

end Conway99.Correspondence
