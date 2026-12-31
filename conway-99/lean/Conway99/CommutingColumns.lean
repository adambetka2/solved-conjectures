module

public import Conway99.CommutingSites

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


def binaryColumn (p : V) : Matrix V V 𝔽 →ₗ[𝔽] (V → 𝔽) where
  toFun Z i := Z i p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def siteSums (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    (V → 𝔽) →ₗ[𝔽] 𝔽 × 𝔽 × 𝔽 where
  toFun f := (∑ i, f i, ∑ i ∈ G.neighborFinset a, f i, ∑ i ∈ G.neighborFinset b, f i)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

lemma commuting_sum_rank (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (n : q ∈ across G x) (t : a ∈ tips G x p) (u : b ∈ tips G x p) (e : a ≠ b) :
    Function.Surjective ((siteSums G a b).comp (boundaryTurnWeight (siteRemainder G x p q))) := by
  let S := siteRemainder G x p q
  obtain ⟨i,hi,ai,bi⟩ := commuting_site_witness h m n t e
  obtain ⟨j,hj,bj,aj⟩ := commuting_site_witness h m n u e.symm
  obtain ⟨k,hk,ak,bk⟩ := commuting_site_outside h m a b q
  have v (S : Finset V) (s : V) (hs : s ∈ S) (c : 𝔽) :
      boundaryTurnWeight S (Pi.single ⟨s,hs⟩ c) = Pi.single s c := by
    funext l
    by_cases w : l = s
    · subst l; simp [boundaryTurnWeight,hs]
    by_cases g : l ∈ S
    · simp [boundaryTurnWeight,g,Subtype.ext_iff,w]
    simp [boundaryTurnWeight,g,w]
  rintro ⟨r,s,t⟩
  refine ⟨Pi.single (⟨i,hi⟩ : ↥S) s + Pi.single ⟨j,hj⟩ t + Pi.single ⟨k,hk⟩ (r - s - t),?_⟩
  simp only [LinearMap.comp_apply,map_add,v]
  simp [siteSums,ai,bi,aj,bj,ak,bk]

variable {Z : Matrix V V 𝔽} {n : ℕ}

lemma commuting_site_sums (m : p ∈ across G x) (l : Z ∈ rootResidues G x n)
    (t : a ∈ tips G x p) (u : b ∈ tips G x p) :
    siteSums G a b (binaryColumn p Z) = 0 := by
  obtain ⟨⟨r,z⟩,f⟩ := commuting_pass l
  obtain ⟨_,c,_,d⟩ := commuting_tests.mp (LinearMap.mem_ker.mp f)
  have w (j : V) (k : j ∈ tips G x p) : ∑ i ∈ G.neighborFinset j, Z i p = 0 := by
    have q := d p m j k
    have v (i : V) : Z j i = 0 :=
      (r.1 _ _).trans (z j (fun s => (mem_across.mp s).2 (mem_tips.mp k).1) i)
    simpa only [bracket_value,v,sum_const_zero,add_zero] using q
  exact Prod.ext (c p) (Prod.ext (w a t) (w b u))

lemma commuting_column_support (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (l : Z ∈ rootExterior G x) (t : Z i p ≠ 0) : i ∈ far G x p := by
  have f := (boundaryTurn_exterior_pair.mp
    (commuting_support h l (i := p) (j := i) fun u => t ((l.1.1 _ _).trans u))).2
  rwa [commuting_far m] at f

lemma commuting_shared_zero (h : G.IsSRGWith 99 14 1 2) (e : G.Adj p q)
    (l : Z ∈ evenSpace G) (z : binaryColumn q Z = 0) (t : Z i p ≠ 0) :
    ¬G.Adj q i := by
  intro qi
  have m : i ∈ across G p := mem_across.mpr
    ⟨fun d => t (by subst i; exact l.2.1 _),fun f => t (l.2.2.1 _ _ f.symm)⟩
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({q} : Finset V).card < (common G p i).card by rw [card_singleton,two h m]; decide)
  obtain ⟨pj,ij⟩ := mem_common.mp hj
  have r : circuit G i j p q :=
    ⟨(mem_across.mp m).1.symm,by simpa using nj,ij,pj.symm,e,qi⟩
  exact t ((l.2.2.2 _ _ _ _ r).trans (congrFun z j))

theorem commuting_column_cost (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (k : q ∈ across G x) (U : Submodule 𝔽 (Matrix V V 𝔽)) (l : U ≤ rootResidues G x n)
    (d : p = q ∨ (G.Adj p q ∧ U ≤ LinearMap.ker (binaryColumn q))) :
    finrank 𝔽 (U.map (binaryColumn p)) + 3 ≤ (siteRemainder G x p q).card := by
  obtain ⟨a,b,e,f⟩ := card_eq_two.mp (tips_card h m)
  have t : a ∈ tips G x p := by rw [f]; simp
  have u : b ∈ tips G x p := by rw [f]; simp
  let S := siteRemainder G x p q
  let E := boundaryTurnWeight S
  let L := (siteSums G a b).comp E
  have v : U.map (binaryColumn p) ≤ (LinearMap.ker L).map E := by
    rintro _ ⟨Z,r,rfl⟩
    let y : ↥S → 𝔽 := fun i => Z i.val p
    have w : E y = binaryColumn p Z := by
      funext i
      change (if z : i ∈ S then Z i p else 0) = Z i p
      by_cases j : Z i p = 0
      · simp [j]
      have g := (commuting_pass (l r)).1
      have c := commuting_column_support h m g j
      refine dite_eq_left ?_
      rcases d with d|⟨d,o⟩
      · subst q; rwa [show S = far G x p from commuting_site_self _ _ _]
      exact mem_sdiff.mpr ⟨c,fun a => commuting_shared_zero h d g.1 (LinearMap.mem_ker.mp (o r)) j
        ((G.mem_neighborFinset _ _).mp a)⟩
    refine ⟨y,LinearMap.mem_ker.mpr ?_,w⟩
    rw [show L = (siteSums G a b).comp E from rfl,LinearMap.comp_apply,w]
    exact commuting_site_sums m (l r) t u
  have r := (Submodule.finrank_mono v).trans (Submodule.finrank_map_le E (LinearMap.ker L))
  have g : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr (commuting_sum_rank h m k t u e)
  have z := L.finrank_range_add_finrank_ker
  rw [g,finrank_top,finrank_prod,finrank_prod,finrank_self,finrank_pi,Fintype.card_coe] at z
  change _ ≤ S.card
  omega

end Conway99.Correspondence
