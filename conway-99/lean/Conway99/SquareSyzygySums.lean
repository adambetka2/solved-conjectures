module

public import Conway99.SquareSyzygyDual

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

variable {P : Submodule ℚ (Matrix V V ℚ)}
local notation "T" => squareSyzygyTriples G
local notation "L" => squareSyzygyAt H P
local notation "B" => squareSyzygyMap G H P
local notation "B₁" => squareSyzygyMap G H (U)
local notation "B₂" => squareSyzygyMap G H (Q)

variable {X : ↥H → P}

local notation "τ" => squareSyzygyTerm H P

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

variable {C : Corners G}

local notation "π₀" => signProjection G
local notation "Σ₀" => squareSyzygySide G

variable {W : Matrix V V ℚ}

local notation "L₁" => squareSyzygyAt H (U)

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)

local notation "D₁" => squareSyzygyDual G H
local notation "Z₀" => squareSyzygySlice G
local notation "δ₀" => squareSyzygyExtend G

lemma squareSyzygy_triplet (s : ↥(T)) (a : i ∈ s.val) (b : j ∈ s.val) (c : k ∈ s.val) :
    s.val = {i,j,k} ↔ ¬ (i = j ∨ i = k ∨ j = k) := by
  have t := (mem_powersetCard.mp (mem_sdiff.mp s.property).1).2
  constructor
  · intro e
    rw [e] at t
    rintro (r|r|r)
    · rw [r,Finset.insert_eq_of_mem (by simp : j ∈ ({j,k} : Finset V))] at t
      by_cases d : j = k <;> simp [d] at t
    · rw [r,Finset.insert_eq_of_mem (by simp : k ∈ ({j,k} : Finset V))] at t
      by_cases d : j = k <;> simp [d] at t
    rw [r,Finset.insert_eq_of_mem (by simp : k ∈ ({k} : Finset V))] at t
    by_cases d : i = k <;> simp [d] at t
  intro u
  have l := not_or.mp u
  have d := not_or.mp l.2
  symm
  exact eq_of_subset_of_card_le (insert_subset a (insert_subset b (singleton_subset_iff.mpr c)))
    (by rw [t,card_eq_three.mpr ⟨i,j,k,l.1,d.1,d.2,rfl⟩])

lemma squareSyzygy_full_sum (p : P ≤ Q) (X : ↥H → P) (s : ↥(T)) :
    2 * (B) X s =
      ∑ i, ∑ j, ∑ k, if s.val = {i,j,k} then L i X j k else 0 := by
  obtain ⟨l,m,n,v⟩ := squareSyzygy_order s
  rw [squareSyzygy_read p X s l m n v,squareSyzygy_sum p X l m n,← v]
  let w (i j k : V) := if s.val = {i,j,k} then L i X j k else 0
  trans ∑ i ∈ s.val, ∑ j ∈ s.val, ∑ k ∈ s.val, w i j k
  · refine sum_congr rfl fun i a => sum_congr rfl fun j b => sum_congr rfl fun k c => ?_
    simp only [w,squareSyzygy_triplet s a b c,ite_not]
  rw [← sum_subset (subset_univ s.val) (f := fun i => ∑ j, ∑ k, w i j k) (by
    intro i _ a
    exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => ite_eq_right fun (e : s.val = {i,j,k}) => a (by rw [e]; simp))]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_subset (subset_univ s.val) (f := fun j => ∑ k, w i j k) (by
    intro j _ b
    exact sum_eq_zero fun k _ => ite_eq_right fun (e : s.val = {i,j,k}) => b (by rw [e]; simp))]
  refine sum_congr rfl fun j _ => sum_subset (subset_univ _) ?_
  intro k _ c
  exact ite_eq_right fun (e : s.val = {i,j,k}) => c (by rw [e]; simp)

lemma squareSyzygy_slice_sum (g : Ω) (i j k : V) :
    (Z₀) i g j k = ∑ s : ↥(T), if s.val = {i,j,k} then g s else 0 := by
  change (if a : ({i,j,k} : Finset V) ∈ T then g ⟨_,a⟩ else 0) = _
  split
  next a =>
    rw [sum_eq_single (⟨_,a⟩ : ↥(T)),ite_eq_left rfl]
    · intro s _ e
      exact ite_eq_right fun m => e (Subtype.ext m)
    simp
  next a =>
    symm
    exact sum_eq_zero fun s _ => ite_eq_right fun (e : s.val = {i,j,k}) => a (e ▸ s.property)

theorem squareSyzygy_collect (p : P ≤ Q) (X : ↥H → P) (g : Ω) :
    ∑ i, ∑ j, ∑ k, (Z₀) i g j k * L i X j k = 2 * ∑ s, g s * (B) X s := by
  simp only [squareSyzygy_slice_sum,sum_mul,ite_mul,zero_mul]
  simp_rw [sum_comm (t := (univ : Finset ↥(T)))]
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_left_comm,squareSyzygy_full_sum p]
  simp only [mul_sum,mul_ite,mul_zero]

end Conway99.Correspondence
