module

public import Conway99.MirrorPairs

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


local notation "A" => G.adjMatrix ℚ

def farEigenspace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x q : V) :=
  eigenspaceE G ⊓ LinearMap.ker (mirrorRestriction (far G x q)ᶜ)

lemma farEigenspace_iff {v : V → ℚ} : v ∈ farEigenspace G x q ↔
    A *ᵥ v = (3 : ℚ) • v ∧ ∀ i ∉ far G x q, v i = 0 := by
  rw [farEigenspace,Submodule.mem_inf,mem_eigenspaceE_iff,LinearMap.mem_ker]
  exact and_congr_right fun _ => ⟨fun d i n => congrFun d ⟨i,mem_compl.mpr n⟩,
    fun d => funext (fun i => d i (mem_compl.mp i.property))⟩

lemma mirror_independent (h : G.IsSRGWith 99 14 1 2) {B : Finset V} (d : B.card ≤ 6) :
    LinearMap.range ((mirrorRestriction B).comp
      ((A).mulVecLin - (3 : ℚ) • LinearMap.id)) = ⊤ := by
  let L := (mirrorRestriction B).comp ((A).mulVecLin - (3 : ℚ) • LinearMap.id)
  have b (i : ↥B) : Pi.single i (1 : ℚ) ∈ LinearMap.range L := by
    obtain ⟨r,e,q⟩ := mirror_private h d i.property
    refine ⟨Pi.single r 1,?_⟩
    funext j
    change (A *ᵥ (Pi.single r 1)) j - 3 * (Pi.single r (1 : ℚ) : V → ℚ) j =
      (Pi.single i (1 : ℚ) : ↥B → ℚ) j
    rw [Matrix.mulVec_single_one]
    by_cases z : j = i
    · subst j
      simp [_root_.SimpleGraph.adjMatrix_apply,e,e.ne]
    obtain ⟨n,k⟩ := q j (mem_erase.mpr ⟨fun g => z (Subtype.ext g),j.property⟩)
    simp [_root_.SimpleGraph.adjMatrix_apply,n,k,z]
  refine top_unique ?_
  intro f _
  have g : ∑ i : ↥B, f i • Pi.single i (1 : ℚ) = f := by funext j; simp [Pi.single_apply]
  exact g ▸ Submodule.sum_mem (LinearMap.range L) (fun i _ => Submodule.smul_mem _ (f i) (b i))

theorem mirror_far_dimension (h : G.IsSRGWith 99 14 1 2) (m : q ∈ across G x) :
    10 ≤ finrank ℚ (farEigenspace G x q) := by
  let B := insert q (insert x (common G x q))
  have d : B.card = 4 := by
    have a : q ∉ insert x (common G x q) := fun z =>
      (mem_insert.mp z).elim (fun k => (mem_across.mp m).1 k.symm)
        (fun k => (mem_common.mp k).2.ne rfl)
    rw [show B = insert q (insert x (common G x q)) from rfl,card_insert_of_notMem a,
      card_insert_of_notMem (show x ∉ common G x q from fun n => (mem_common.mp n).1.ne rfl),
      two h m]
  have r (j : V) (w : j ∈ B) (i : V) (s : i ∈ far G x q) : j ≠ i ∧ ¬G.Adj j i := by
    obtain ⟨a,b,c⟩ := mem_far.mp s
    rcases mem_insert.mp w with l|l
    · subst j; exact mem_across.mp b
    rcases mem_insert.mp l with l|l
    · subst j; exact mem_across.mp a
    exact ⟨fun n => (mem_across.mp a).2 (n ▸ (mem_common.mp l).1),fun e => c j l e.symm⟩
  let L := (mirrorRestriction B).comp ((A).mulVecLin - (3 : ℚ) • LinearMap.id)
  let R := mirrorRestriction (far G x q)ᶜ
  have t : eigenspaceE G ⊔ LinearMap.ker R ≤ LinearMap.ker L := by
    refine sup_le ?_ ?_
    · intro v e
      apply LinearMap.mem_ker.mpr
      funext j
      exact sub_eq_zero.mpr (congrFun ((mem_eigenspaceE_iff _).mp e) j.val)
    intro v e
    have u (i : V) (n : i ∉ far G x q) : v i = 0 :=
      congrFun (LinearMap.mem_ker.mp e) ⟨i,mem_compl.mpr n⟩
    apply LinearMap.mem_ker.mpr
    funext j
    change (A *ᵥ v) j - 3 * v j = 0
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,
      u j (fun s => (r j j.property j s).1 rfl),mul_zero,sub_zero]
    exact sum_eq_zero fun i f => u i (fun s => (r j j.property i s).2
      ((G.mem_neighborFinset _ _).mp f))
  have a := Submodule.finrank_mono t
  have b := L.finrank_range_add_finrank_ker
  have c := R.finrank_range_add_finrank_ker
  have f := Submodule.finrank_sup_add_finrank_inf_eq (eigenspaceE G) (LinearMap.ker R)
  have g := Submodule.finrank_le (LinearMap.range R)
  rw [show LinearMap.range L = ⊤ from mirror_independent h (by omega : B.card ≤ 6),
    finrank_top,finrank_pi,Fintype.card_coe,d,finrank_pi,h.card] at b
  rw [finrank_pi,h.card] at c
  rw [finrank_pi,Fintype.card_coe,card_compl,h.card,far_size h m] at g
  rw [finrank_eigenspaceE h] at f
  change 10 ≤ finrank ℚ ↥(eigenspaceE G ⊓ LinearMap.ker R)
  omega

end Conway99.Correspondence
