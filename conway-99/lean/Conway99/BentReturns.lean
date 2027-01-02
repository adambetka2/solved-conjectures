module

public import Conway99.JointCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Transport CornerForms
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem bend_coincidences (h : G.IsSRGWith 99 14 1 2) :
    bendMass h = 4 * (∑ w : Walk G, met w) := by
  classical
  have count : (∑ c : G.Dart, #(wedgePairs h c)) = #(bentWalks h) :=
    le_antisymm (wedge_count h) (by exact_mod_cast wedge_walks h)
  let W := univ.sigma fun c : G.Dart => wedgePairs h c
  have valid (s : Σ _ : G.Dart, G.Dart × G.Dart) (m : s ∈ W) :
      (parallel G).Adj s.2.1 s.2.2 := (mem_wedges.mp (mem_sigma.mp m).2).1
  have bij : #W = #{w : Walk G | w.meets} := by
    refine card_bij (fun s m => Walk.of (square_iff.mp (valid s m).symm).rev) ?_ ?_ ?_
    · rintro ⟨c,a,b⟩ m
      obtain ⟨q,r,t,n⟩ := mem_wedges.mp (mem_sigma.mp m).2
      have u := square_iff.mp q
      have v := square_iff.mp r
      refine mem_filter.mpr ⟨mem_univ _,tip h a,c.fst,c.snd,?_⟩
      change Coincidence G (tip h a) a.fst a.snd c.fst c.snd b.fst b.snd
      exact ⟨(tip_left h a).symm,(tip_right h a).symm,t.symm ▸ (tip_left h c).symm,
        t.symm ▸ (tip_right h c).symm,a.adj,c.adj,u.2.2.2.2.2,v.2.2.2.2.2,u.2.2.2.1.symm,
        v.2.2.2.1.symm,b.adj,(wedge_apart h q r n).1⟩
    · rintro ⟨c,a,b⟩ m ⟨c',a',b'⟩ m' e
      have f : (b.fst,a.fst,a.snd,b.snd) = (b'.fst,a'.fst,a'.snd,b'.snd) :=
        congrArg Subtype.val e
      simp only [Prod.mk.injEq] at f
      have aa := _root_.SimpleGraph.Dart.ext a a' (Prod.ext f.2.1 f.2.2.1)
      have bb := _root_.SimpleGraph.Dart.ext b b' (Prod.ext f.1 f.2.2.2)
      subst a' b'
      obtain ⟨q,r,t,n⟩ := mem_wedges.mp (mem_sigma.mp m).2
      obtain ⟨_,r',t',n'⟩ := mem_wedges.mp (mem_sigma.mp m').2
      have cc : c = c' := wedge_unique h q r r' t t' n n'
      subst c'
      rfl
    · intro w m
      obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h (mem_filter.mp m).2
      let a : G.Dart := ⟨(u,y),c.uy⟩
      let b : G.Dart := ⟨(x,v),c.xv⟩
      let d : G.Dart := ⟨(g,k),c.gk⟩
      have ta : tip h a = r := Diagonal.unique h c.uy (tip_left h a) (tip_right h a) c.ru.symm c.ry.symm
      have td : tip h d = r := Diagonal.unique h c.gk (tip_left h d) (tip_right h d) c.rg.symm c.rk.symm
      refine ⟨⟨d,a,b⟩,mem_sigma.mpr ⟨mem_univ _,mem_wedges.mpr ⟨?_,?_,ta.trans td.symm,?_⟩⟩,rfl⟩
      · exact ((square_iff (a := b) (b := a)).mpr (c.walk h).rev).symm
      · exact ((square_iff (a := b) (b := d)).mpr (c.swap.walk h).rev).symm
      · exact fun eq => c.ug (congrArg (fun l : G.Dart => l.fst) eq)
  have size : #W = #(bentWalks h) := (card_sigma _ _).trans count
  rw [bend_walks h,← size,bij]
  simp only [met,sum_boole]

theorem bend_prisms (h : G.IsSRGWith 99 14 1 2) :
    3 * bendMass h + 2 * returnMass G ≤ 66528 := by
  rw [bend_coincidences h,return_mass_prisms h]
  linarith only [met_third h]

noncomputable def unusedMeetings (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  5544 - 4 * ((prismPairs G).card : ℚ) - ∑ w : Walk G, met w

theorem eight_obstruction (h : G.IsSRGWith 99 14 1 2) (r : 8 ≤ Module.finrank ℚ (edgeKernel G)) :
    (prismPairs G).card ≤ 594 ∧
    1707 < (∑ w : Walk G, met w) + 13/5 * ((prismPairs G).card : ℚ) ∧
    113554 + 34 * ((prismPairs G).card : ℚ) + 12 * unusedMeetings G < mobiusMass G := by
  have k : (8 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast r
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have f := coincidence_fold h
  have b := bend_coincidences h
  have a := return_mass_prisms h
  refine ⟨?_,?_,?_⟩
  · have t := weighted_bent_test h (-151) (-329) 42 105 (by norm_num) (by norm_num) (by norm_num)
    unfold bentBound stepBound crossBound at t
    by_contra! e
    have q : (595 : ℚ) ≤ (prismPairs G).card := by exact_mod_cast Nat.succ_le_of_lt e
    linarith only [k,t,f,q,b,a,met_third h]
  · have t := weighted_bent_test h (-16) (-346) 60 49 (by norm_num) (by norm_num) (by norm_num)
    unfold bentBound stepBound crossBound at t
    linarith only [k,t,f,b,a,p]
  · have t := weighted_bent_test h (-13) (-365) 39 20 (by norm_num) (by norm_num) (by norm_num)
    unfold bentBound stepBound crossBound at t
    unfold unusedMeetings
    linarith only [k,t,b,a,p,met_third h,fold_fourth_mobius h]

theorem lower_endpoint (h : G.IsSRGWith 99 14 1 2) (e : Module.finrank ℚ (squareSpace G) = 290) :
    Module.finrank ℚ (edgeKernel G) = 8 ∧ Module.finrank ℚ (periodSpace G) = 0 ∧
    (Diagonal.grids G).card = 0 ∧ (prismPairs G).card ≤ 594 ∧
    1707 < (∑ w : Walk G, met w) + 13/5 * ((prismPairs G).card : ℚ) ∧
    113554 + 34 * ((prismPairs G).card : ℚ) + 12 * unusedMeetings G < mobiusMass G := by
  have t := period_rank h
  have k := edge_eight h
  have q : Module.finrank ℚ (edgeKernel G) = 8 := by omega
  have z : Module.finrank ℚ (periodSpace G) = 0 := by omega
  refine ⟨q,z,?_,eight_obstruction h q.ge⟩
  have g := grid_period h
  have r := grid_full h (by omega)
  omega

theorem bent_seven (h : G.IsSRGWith 99 14 1 2)
    (c : 595 ≤ (prismPairs G).card ∨
      (∑ w : Walk G, met w) + 13/5 * ((prismPairs G).card : ℚ) ≤ 1707 ∨
      mobiusMass G ≤ 113554 + 34 * ((prismPairs G).card : ℚ) + 12 * unusedMeetings G) :
    Module.finrank ℚ (edgeKernel G) ≤ 7 ∧ 291 ≤ Module.finrank ℚ (squareSpace G) ∧
      (29 ≤ (Diagonal.grids G).card → 320 ≤ Module.finrank ℚ (squareSpace G)) := by
  have k : Module.finrank ℚ (edgeKernel G) ≤ 7 := by
    by_contra! n
    obtain ⟨a,b,d⟩ := eight_obstruction h n
    rcases c with p|p|p
    · omega
    · exact (not_le_of_gt b) p
    · exact (not_le_of_gt d) p
  have t := period_rank h
  refine ⟨k,by omega,?_⟩
  intro g
  by_cases e : (Diagonal.grids G).card = 29
  · have q := grid_full h (by rw [e]; norm_num)
    omega
  · exact grid_square_eight h (by omega)

theorem bent_six (h : G.IsSRGWith 99 14 1 2)
    (c : mobiusMass G ≤ 41597 + 16 * ((prismPairs G).card : ℚ) + 8 * unusedMeetings G) :
    Module.finrank ℚ (edgeKernel G) ≤ 6 ∧ 292 ≤ Module.finrank ℚ (squareSpace G) := by
  have k : Module.finrank ℚ (edgeKernel G) ≤ 6 := by
    by_contra! n
    have r : (7 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast Nat.succ_le_of_lt n
    have t := weighted_bent_test h (-11) (-385) 32 9 (by norm_num) (by norm_num) (by norm_num)
    have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
    unfold bentBound stepBound crossBound at t
    unfold unusedMeetings at c
    linarith only [r,c,t,p,bend_coincidences h,return_mass_prisms h,met_third h,fold_fourth_mobius h]
  have z := period_rank h
  exact ⟨k,by omega⟩

theorem prism_interval (h : G.IsSRGWith 99 14 1 2) (p : 595 ≤ (prismPairs G).card) :
    291 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 715 := by
  exact ⟨(bent_seven h (Or.inl p)).2.1,joint_ceiling h (Or.inr (Or.inl (by omega)))⟩

end Conway99.Correspondence
