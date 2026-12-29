module

public import Conway99.DirectionCount

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def incidence (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Face G) V (ZMod 3) := Matrix.of fun L x => if x ∈ L.val then 1 else 0

noncomputable def labels (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  LinearMap.ker (incidence G).mulVecLin

noncomputable def restrictLabels (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    labels G →ₗ[ZMod 3] (S → ZMod 3) :=
  LinearMap.pi fun y : S => (LinearMap.proj y.val).comp (labels G).subtype

noncomputable def starKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  LinearMap.ker (restrictLabels G (insert x (G.neighborFinset x)))

lemma restrict_zero {c : labels G} {S : Finset V} :
    c ∈ LinearMap.ker (restrictLabels G S) ↔ ∀ y ∈ S, c.val y = 0 := by
  constructor
  · intro h y hy
    exact congrFun (LinearMap.mem_ker.mp h) ⟨y,hy⟩
  · intro h
    exact LinearMap.mem_ker.mpr (funext fun y => h y y.property)

lemma line_sum (c : labels G) {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) : c.val x + c.val y + c.val z = 0 := by
  let L : Face G := ⟨{x,y,z},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)⟩
  have b : (incidence G).mulVecLin c.val = 0 := LinearMap.mem_ker.mp c.property
  have q := congrFun b L
  simp only [mulVecLin_apply, mulVec, dotProduct, incidence, of_apply, ite_mul, one_mul,
    zero_mul, ← sum_filter, Pi.zero_apply] at q
  rw [show univ.filter (fun y => y ∈ L.val) = L.val by ext; simp] at q
  simpa [L,xy.ne,xz.ne,yz.ne,add_assoc] using q

noncomputable def localStar (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Star G x (starKernel G x) := by
  let E (y : V) : starKernel G x →ₗ[ZMod 3] ZMod 3 :=
    ((LinearMap.proj y).comp (labels G).subtype).comp (starKernel G x).subtype
  have e (y : V) (m : y ∈ insert x (G.neighborFinset x)) : E y = 0 := by
    exact LinearMap.ext fun c => restrict_zero.mp c.property _ m
  have a {y z u : V} (yz : G.Adj y z) (yu : G.Adj y u) (zu : G.Adj z u) :
      E y + E z + E u = 0 := by
    exact LinearMap.ext fun c => line_sum c.val yz yu zu
  exact ⟨h,E,e x (mem_insert_self _ _),fun y m => e y (by simp [m]),@a,
      fun t m => Subtype.ext (Subtype.ext (funext m))⟩

theorem star_dimension (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Module.finrank (ZMod 3) (starKernel G x) ≤ 3 := by
  classical
  exact (localStar h x).dimension

theorem star_nullity (h : G.IsSRGWith 99 14 1 2) (x : V) :
    Module.finrank (ZMod 3) (starKernel G x) ≤ 4 :=
  (star_dimension h x).trans (by decide)

lemma star_sample (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∃ S : Finset V, S.card ≤ 8 ∧ ∀ f : V → ZMod 3,
      (∀ y u, G.Adj x y → G.Adj x u → G.Adj y u → f x + f y + f u = 0) →
      (∀ y ∈ S, f y = 0) → ∀ y ∈ insert x (G.neighborFinset x), f y = 0 := by
  let T := univ.filter (fun L : Face G => x ∈ L.val)
  have size : T.card = 7 := by
    have q := star h x
    simp only [Rigidity.mark, sum_boole] at q
    unfold T
    omega
  have b (L : Face G) : ∃ y ∈ L.val, y ≠ x :=
    exists_mem_ne (by rw [(triangle_face L).card_eq]; decide) x
  choose p hp np using b
  let S := insert x (T.image p)
  refine ⟨S, (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans
    (by rw [size])), ?_⟩
  intro f hsum e
  have z : f x = 0 := e x (mem_insert_self _ _)
  intro y hy
  rcases mem_insert.mp hy with rfl|m
  · exact z
  have xy := (G.mem_neighborFinset _ _).mp m
  obtain ⟨u,xu,yu⟩ := Diagonal.triangle h xy
  let L : Face G := ⟨{x,y,u},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xu,yu⟩)⟩
  have l : L ∈ T := by simp [T,L]
  have k := e (p L) (mem_insert_of_mem (mem_image_of_mem p l))
  have a := hp L
  change p L ∈ ({x,y,u} : Finset V) at a
  simp only [mem_insert, mem_singleton, np L, false_or] at a
  rcases a with t|t
  · rwa [t] at k
  · have g := hsum y u xy xu yu
    rw [t] at k
    simpa [z,k] using g

lemma sampling (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∃ S : Finset V, S.card ≤ 8 ∧ LinearMap.ker (restrictLabels G S) ≤ starKernel G x := by
  obtain ⟨S,m,r⟩ := star_sample h x
  exact ⟨S,m,fun c k => restrict_zero.mpr
    (r c.val (fun _ _ => line_sum c) (restrict_zero.mp k))⟩

theorem nullity (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank (ZMod 3) (labels G) ≤ 12 := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  obtain ⟨S,n,k⟩ := sampling h x
  have a := (Submodule.finrank_mono k).trans (star_nullity h x)
  have b := (LinearMap.range (restrictLabels G S)).finrank_le
  rw [Module.finrank_pi, Fintype.card_coe] at b
  have := (restrictLabels G S).finrank_range_add_finrank_ker
  omega

theorem ternary_rank (h : G.IsSRGWith 99 14 1 2) : 87 ≤ (incidence G).rank := by
  have a := (incidence G).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, h.card, finrank_range_mulVecLin] at a
  have b := nullity h
  unfold labels at b
  omega

end Conway99.Ternary
