module

public import Conway99.LineStarSkew
public import Conway99.BalancedColumns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

variable {u v : V}

local notation "W" => edgeHalf G

local notation "L" => lineStarResponse G
local notation "σ" => exchangeDiagonals G

lemma LineStarMode.exchange_pair (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G i u j v) :
    σ (L t Y) i j = (t + 2) * Y u v - (Y i u + Y i v) := by
  change (L t Y - (2 : ℚ) • signProjection G (L t Y)) i j = _
  rw [Matrix.sub_apply,Matrix.smul_apply,sign_circuit h _ w,smul_eq_mul,
    p.response_pair h w,p.response_pair h w.rot,p.response_pair h w.rot.rot,
    p.response_pair h w.rot.rot.rot,p.symm.apply i j,p.symm.apply u v,
    p.symm.apply i v,p.symm.apply i u,p.symm.apply j u,p.symm.apply j v]
  ring

lemma lineStar_exchange_close (X : Matrix V V ℚ) (a : j ∉ Diagonal.across G i) :
    σ X i j = X i j := by
  change (X - (2 : ℚ) • signProjection G X) i j = _
  rw [Matrix.sub_apply,Matrix.smul_apply,sign_apply,ite_eq_right a,smul_zero,sub_zero]

theorem LineStarMode.exchange_identity (p : LineStarMode G t Y)
    (h : G.IsSRGWith 99 14 1 2) :
    σ (L t Y) = L t Y + (t + 2) • (σ Y - Y) := by
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  by_cases a : j ∈ Diagonal.across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h a
    rw [p.exchange_pair h q,p.response_pair h q,exchange_entry h p.symm q]
    ring
  rw [lineStar_exchange_close _ a,lineStar_exchange_close Y a]
  ring

lemma LineStarMode.exchange_zero (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (e : t + 2 ≠ 0) (z : σ (L t Y) = 0) : Y = 0 := by
  apply p.response_zero h e
  rw [← exchange_twice h (L t Y),z,map_zero]

theorem LineStarMode.turn_zero (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (e : t + 2 ≠ 0) (q : lineStarLevel G Y)
    (z : ∀ ⦃i u j v⦄, circuit G i u j v → (t + 2) * Y u v = Y i u + Y i v) :
    Y = 0 := by
  apply p.exchange_zero h e
  ext i j
  rw [Matrix.zero_apply]
  by_cases a : j ∈ Diagonal.across G i
  · obtain ⟨u,v,w⟩ := circuit_of_across h a
    rw [p.exchange_pair h w,z w,sub_self]
  rw [lineStar_exchange_close _ a]
  by_cases d : i = j
  · subst j
    exact p.response_diag i
  exact p.response_edge h q (by
    by_contra f
    exact a (Diagonal.mem_across.mpr ⟨d,f⟩))

end Conway99.Correspondence
