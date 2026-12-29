module

public import Conway99.ProductSigns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f g : V → ℚ} {x y z u v : V}

def SquareProduct (G : _root_.SimpleGraph V) (g : V → ℚ) : Prop :=
  ∀ ⦃x u y v⦄, circuit G x u y v → g x * g y = g u * g v

def near (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (g : V → ℚ) (x : V) : ℚ :=
  ∑ y ∈ G.neighborFinset x, g y

lemma mate_near (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) (x : V) :
    ∑ y ∈ G.neighborFinset x, g (mate h x y) = near G g x := by
  refine sum_nbij' (fun y => mate h x y) (fun y => mate h x y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
  · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
  all_goals
    intro y a
    have b : G.Adj x y := by simpa using a
    exact mate_eq h (mate_adj h b).1 b (mate_adj h b).2.symm

lemma near_relation (h : G.IsSRGWith 99 14 1 2) (p : SquareProduct G g) (a : G.Adj x u) :
    g x * (near G g u - g x - g (mate h x u)) = g u * (near G g x - g u - g (mate h x u)) := by
  let b : G.Dart := ⟨(x,u),a⟩
  have s : ∑ d ∈ (parallel G).neighborFinset b, g b.fst * g d.snd =
      ∑ d ∈ (parallel G).neighborFinset b, g b.snd * g d.fst := by
    refine sum_congr rfl fun d m => ?_
    exact p (square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))
  have t := exterior_load h b.symm g
  rw [tip_flip] at t
  rw [← mul_sum,← mul_sum,parallel_sum h (tip_left h b) (tip_right h b) g,
    parallel_sum_snd h (tip_left h b) (tip_right h b) g,exterior_load] at s
  change g x * _ = _ at s
  change (∑ x ∈ exterior G b.snd b.fst (tip h b), g x) = near G g u - g x - g (mate h x u) at t
  rw [t] at s
  exact s

lemma near_twice (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) (x : V) :
    ∑ u ∈ G.neighborFinset x, near G g u = 12 * g x - near G g x + 2 * ∑ y, g y := by
  have l (k : V → ℚ) (x : V) : near G k x = (G.adjMatrix ℚ *ᵥ k) x :=
    (_root_.SimpleGraph.adjMatrix_mulVec_apply _ _ _).symm
  have e : ∑ u ∈ G.neighborFinset x, near G g u = (G.adjMatrix ℚ *ᵥ (G.adjMatrix ℚ *ᵥ g)) x := by
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    exact sum_congr rfl fun u _ => l g u
  rw [e,mulVec_mulVec,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    l g x]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  congr 2
  simp [mulVec,dotProduct,onesMatrix]

lemma far_identity (h : G.IsSRGWith 99 14 1 2) (p : SquareProduct G g) (x : V) :
    2 * g x * ∑ y, g y = 2 * (g x)^2 + 2 * g x * near G g x + (near G g x)^2 -
      ∑ y ∈ G.neighborFinset x, (g y)^2 - ∑ y ∈ G.neighborFinset x, g y * g (mate h x y) := by
  have s := sum_congr (s₁ := G.neighborFinset x) rfl fun u m =>
    near_relation h p (show G.Adj x u by simpa using m)
  simp only [mul_sub,sum_sub_distrib,← mul_sum,near_twice h,mate_near h,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul,← sum_mul] at s
  rw [h.regular x] at s
  change _ = near G g x * near G g x - _ - _ at s
  simp only [← sq] at s
  push_cast at s
  linarith

lemma product_square (p : SquareProduct G g) : SquareProduct G fun x => (g x)^2 := by
  intro x u y v q
  change (g x)^2 * (g y)^2 = (g u)^2 * (g v)^2
  rw [← mul_pow,p q,mul_pow]

end Conway99.Correspondence
