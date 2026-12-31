module

public import Conway99.LineDegree
public import Conway99.LineExtension
public import Conway99.LineFree
public import Conway99.LineGirth
public import Conway99.LineOutside
public import Conway99.LineQuad

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T E F : Finset V}

local notation "modes" => siteModes (eigenspaceF G)

theorem line_seven (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (sub : S ⊆ outerPoints G T) (hd : finrank ℚ (modes S) = 7) :
    finrank ℚ (outerRemainder G S) ≤ 8 := by
  classical
  by_contra! no
  have b := branch_saving h t sub (by omega)
  dsimp only at b
  rw [hd,show (7 - 2 : ℕ).choose 2 = 10 by decide] at b
  let H := modes S
  let Q := (outerRemainder G S).map (branchRestrict H)
  have w : H ≤ eigenspaceF G := fun _ q => q.1
  have p : ∀ X ∈ outerRemainder G S, X.IsSymm ∧ (∀ i, X i i = 0) ∧
      (∀ i j, G.Adj i j → X i j = 0) ∧ ∀ j, X.col j ∈ H := fun _ m => m
  have size : finrank ℚ Q = 9 := (line_size p rfl).trans (by omega)
  have rad : ∀ B ∈ Q, B ≠ 0 → finrank ℚ (LinearMap.ker B) + 4 ≤ finrank ℚ H := by
    rintro _ ⟨X,m,rfl⟩
    exact line_radical h w (p X m)
  obtain ⟨s,edge⟩ := line_geometry h w (by unfold H; omega) p (Q := Q) rfl (line_tangent h t sub hd size)
  obtain ⟨n,np,L,Γ,l,sp,cover⟩ := line_cover h w s edge
  let : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  obtain ⟨lo,hm,hp⟩ := line_sections h (S := S) rfl s l sp cover
  have budget := line_section_bound h (S := S) rfl s l sp cover
  obtain ⟨k4,k5⟩ := line_restrictions h w s edge hd rad l hm
  have k6 : ∀ U, (∃ i, L i ≤ U) → finrank ℚ U = 6 → finrank ℚ (lineVanishing Q U) = 0 :=
    fun U _ => line_vanish_six hd rad U
  have km := line_vanish_mem (Q := Q)
  have free := line_free s l size k4
  have pair := line_pair h hd
  have tri := line_tri s l
  have quad := line_quad s l size hd hp hm tri free pair
  obtain ⟨deg,hidden⟩ := line_degree s l size hd free pair
  change 2 * Fintype.card (Fin n) ≤ finrank ℚ (modes S) + Γ.edgeFinset.card at lo
  rw [hd] at lo
  rcases line_girth Γ deg lo hm hp tri quad with
    ⟨a,b,c,d,e,nd,ab,bc,cd,de,ea⟩ | ⟨order,a,b,c,d,e,f,nd,ab,bc,cd,de,ef,fa⟩
  · obtain ⟨U,du,uc,uk,z⟩ := line_corners_five s l size km k4 k5 a b c d e nd ab bc cd de ea
    exact line_five_exclude s l hd sp budget deg hm tri quad hidden km (line_vanish_inj s hd rad)
      a b c d e nd ab bc cd de ea U du uc uk z
  obtain ⟨U,du,uc,z⟩ := line_corners_six s l size hd budget deg quad hidden km k4 k5 k6
    a b c d e f nd ab bc cd de ef fa
  exact line_six_exclude l hd budget deg order hidden a b c d e f nd ab bc cd de ef fa U du uc z

theorem line_saving (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (l : S ⊆ outerPoints G T) (k : 5 ≤ finrank ℚ (modes S)) :
    let d := finrank ℚ (modes S)
    finrank ℚ (outerRemainder G S) + max 1 (d - 5) ≤ (d - 2).choose 2 := by
  dsimp only
  induction hd : finrank ℚ (modes S) using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    by_cases small : d ≤ 6
    · have a := branch_saving h t l k
      dsimp only at a
      rw [hd] at a
      omega
    by_cases b : d = 7
    · have a := line_seven h t l (hd.trans b)
      rw [b,show (7 - 2 : ℕ).choose 2 = 10 by decide]
      omega
    by_cases n : outerRemainder G S = ⊥
    · rw [n,finrank_bot,Nat.choose_two_right]
      have a := Nat.mul_le_mul_right (d-3) (show 2 ≤ d-2 by omega)
      rw [show d-2-1 = d-3 by omega]
      omega
    obtain ⟨i,e,c⟩ := branch_delete h t l n
    have a := ih (d-1) (by omega) ((erase_subset i S).trans l) (by omega) (by omega)
    rw [show d-2 = (d-3).succ by omega,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [show d-1-2 = d-3 by omega] at a
    change _ ≤ d-3 + (d-3).choose 2
    split at c <;> omega

theorem line_twelve (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) : finrank ℚ (outerRemainder G (outerPoints G T \ F)) ≤ 12 := by
  have b := line_saving h t (show outerPoints G T \ F ⊆ outerPoints G T from sdiff_subset)
    (by rw [outer_samples_left h t p]; decide)
  dsimp only at b
  rw [outer_samples_left h t p,show (8-2 : ℕ).choose 2 = 15 by decide] at b
  omega

def LineTestBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      finrank ℚ (squareSpace G) ≤ finrank ℚ (outerTest G T E F) ∧
      finrank ℚ (outerTest G T E F) ≤ finrank ℚ (squareSpace G) + 12

theorem line_test_bound : LineTestBound := by
  intro V _ _ G _ h T E F t p
  refine ⟨Submodule.finrank_mono (square_le_outer G T E F),?_⟩
  rw [outer_test_excess h t p.2.2.2.1 F]
  exact Nat.add_le_add_left ((Submodule.finrank_mono inf_le_right).trans (line_twelve h t p)) _

theorem line_limits (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    289 ≤ finrank ℚ (outerTest G T E F) ∧ finrank ℚ (outerTest G T E F) ≤ 735 := by
  have a := line_test_bound h T E F t p
  have u := gap_ceiling h
  exact ⟨(square_lower_nine h).trans a.1,by omega⟩

theorem line_ceiling : OuterTestCeiling 735 := by
  intro V _ _ G _ h
  obtain ⟨T⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Transport.Face G) by rw [Transport.face_count h]; decide)
  have t := Transport.triangle_face T
  obtain ⟨E,F,p⟩ := outer_samples_exist h t
  exact ⟨T.val,E,F,t,p,(line_limits h t p).2⟩

theorem line_no_extra (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (e : Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E)) :
    finrank ℚ (outerTest G T E ∅) ≤ finrank ℚ (squareSpace G) + 47 := by
  rw [outer_test_excess h t e ∅,sdiff_empty]
  apply Nat.add_le_add_left
  apply (Submodule.finrank_mono inf_le_right).trans
  have b := line_saving h t (S := outerPoints G T) (Subset.refl _) (by
    rw [(outer_mode_ranks h T t).2.2]; omega)
  dsimp only at b
  rw [(outer_mode_ranks h T t).2.2] at b
  have m := fringe_constants_five h t
  rw [Nat.choose_two_right] at b
  have z : (8 + finrank ℚ (fringeConstants G T) - 2) *
      (8 + finrank ℚ (fringeConstants G T) - 2 - 1) ≤
      100 + 2 * finrank ℚ (fringeConstants G T) := by
    have := Nat.mul_le_mul_right (finrank ℚ (fringeConstants G T)) m
    rw [show 8 + finrank ℚ (fringeConstants G T) - 2 = finrank ℚ (fringeConstants G T) + 6 by omega,
      show finrank ℚ (fringeConstants G T) + 6 - 1 = finrank ℚ (fringeConstants G T) + 5 by omega]
    nlinarith
  omega

theorem line_bare (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (outerTest G T ∅ ∅) ≤ finrank ℚ (squareSpace G) + 200 := by
  obtain ⟨E,F,p⟩ := outer_samples_exist h t
  have a := line_no_extra h t p.2.2.2.1
  have b := outer_pair_cost h t E ∅
  rw [(outer_test_size h t p).2.1] at b
  omega

theorem line_samples (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    ∃ D : Finset (V × V), D.card ≤ 12 ∧
      (∀ a ∈ D, a.1 ∈ outerPoints G T \ F ∧ a.2 ∈ outerPoints G T \ F ∧
        a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2) ∧
      ∀ X ∈ outerTest G T E F, X ∈ squareSpace G ↔ ∀ a ∈ D, shift G X a.1 a.2 = 0 := by
  obtain ⟨D,c,m,b⟩ := far_form_samples G (outerPoints G T \ F) (outerRemainder G (outerPoints G T \ F))
    (fun _ q => ⟨q.1,q.2.1,q.2.2.1,fun j => (q.2.2.2 j).2⟩)
  refine ⟨D,c.le.trans (line_twelve h t p),m,fun X q => ⟨fun z a _ => ?_,fun v => ?_⟩⟩
  · rw [show shift G X = 0 from z.2.2]; rfl
  · exact ⟨q.1,(show Opposed G X from q.1).symm,b _ (outer_remainder_mem h t p.2.2.2.1 q) v⟩

theorem line_transfer (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) :
    1344 ≤ outerTestRank G T E F ∧
    (1529 ≤ outerTestRank G T E F → outerTestRank G T E F ≤ 1617 →
      450 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 550) := by
  have a := line_test_bound h T E F t p
  have b := Submodule.finrank_mono (square_le_outer G T E F)
  have c := outer_test_rank h T E F
  have u := (line_limits h t p).2
  omega

theorem line_steps (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (p : OuterSamples G T E F) (n : ℕ) (hn : n ≤ 3) :
    ∃ D ⊆ outerPoints G T \ F, D.card = n ∧
      finrank ℚ (outerTest G T E (F ∪ D)) + max 1 (3-n) ≤
        finrank ℚ (squareSpace G) + (6-n).choose 2 := by
  have d := outer_samples_left h t p
  obtain ⟨D,s,c,a⟩ := sites_choose (eigenspaceF G) (outerPoints G T \ F) n (by omega)
  have r := sites_delete_rank (eigenspaceF G) (outerPoints G T \ F) D
  rw [LinearMap.range_eq_top.mpr a,finrank_top,finrank_pi,Fintype.card_coe,c,d] at r
  have u : outerPoints G T \ (F ∪ D) = (outerPoints G T \ F) \ D := by
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  let S := outerPoints G T \ (F ∪ D)
  have v : finrank ℚ (modes S) = 8-n := by unfold S; rw [u]; omega
  have b := line_saving h t (S := S) sdiff_subset (by omega)
  dsimp only at b
  rw [v,show 8-n-5 = 3-n by omega,show 8-n-2 = 6-n by omega] at b
  have y := Submodule.finrank_mono (show (signs G).map (shift G) ⊓ outerRemainder G S ≤
    outerRemainder G S from inf_le_right)
  refine ⟨D,s,c,?_⟩
  rw [outer_test_excess h t p.2.2.2.1 (F ∪ D)]
  unfold S at *
  omega

end Conway99.Correspondence
