module

public import Conway99.SquareSyzygyAxisReturn

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "D₀" => SquareSyzygySingle G g t
local notation "B₀" => squareSyzygyLinks G

def SquareSyzygyMatched (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k : V) :=
  ∃ a ∈ common G i j, ∃ b ∈ common G i k, G.Adj a b

lemma SquareSyzygyAxis.Row.links (h : G.IsSRGWith 99 14 1 2)
    (r : SquareSyzygyAxis G i a b) (c d : ↥(exterior G i a b)) :
    (B₀) i (r.left c).val (r.right d).val =
      (B₀) i (r.left d).val (r.right c).val := by
  rw [squareSyzygyLinks,squareSyzygyLinks,(r.first_square c).parents h,
    (r.first_square d).parents h,(r.second_square c).parents h,(r.second_square d).parents h]
  ext w
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem SquareSyzygyAxis.Row.four_tips (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : r.Row g t c d)
    (u : (D₀) i (r.left c).val (r.right d).val) :
    Diagonal.turn G (r.left c).val (r.right d).val i +
    Diagonal.turn G (r.right d).val (r.left c).val i = 4 := by
  have q := s.closed h p u
  rw [← squareSyzygy_overlap_count h q,← SquareSyzygyAxis.Row.links h r c d,inter_self,
    SquareSyzygyLevel.four h s]
  norm_num

theorem SquareSyzygyLevel.chart (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) (v : a ∈ common G i j) (w : b ∈ common G i k) (l : G.Adj a b) :
    ∃ (r : SquareSyzygyAxis G i a b) (c d : ↥(exterior G i a b)),
      (r.left c).val = j ∧ (r.right d).val = k ∧ r.Row g t c d := by
  obtain ⟨ia,ja⟩ := mem_common.mp v
  obtain ⟨ib,kb⟩ := mem_common.mp w
  obtain ⟨r⟩ := squareSyzygy_axis_exists h ia ib l
  have jm : j ∈ exterior G a i b := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨(mem_across.mp s.1).1.symm,by simpa using ja.symm⟩⟩
    rintro rfl
    exact (mem_across.mp s.1).2 ib
  have km : k ∈ exterior G b i a := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨(mem_across.mp s.swap.1).1.symm,by simpa using kb.symm⟩⟩
    rintro rfl
    exact (mem_across.mp s.swap.1).2 ia
  obtain ⟨c,hc⟩ := r.left.surjective ⟨j,jm⟩
  obtain ⟨d,hd⟩ := r.right.surjective ⟨k,km⟩
  refine ⟨r,c,d,congrArg Subtype.val hc,congrArg Subtype.val hd,?_⟩
  rw [SquareSyzygyAxis.Row,hc,hd]
  exact s

theorem SquareSyzygyLevel.single_matched (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (u : (D₀) i j k) (m : SquareSyzygyMatched G i j k) :
    Diagonal.turn G j k i + Diagonal.turn G k j i = 4 := by
  obtain ⟨a,v,b,w,l⟩ := m
  obtain ⟨r,c,d,rfl,rfl,z⟩ := s.chart h v w l
  exact z.four_tips h p u

end Conway99.Correspondence
