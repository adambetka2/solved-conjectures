module

public import Conway99.GridPeriods
public import Conway99.EdgeMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

def PeriodsFromGrids : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → (∀ σ : G ≃g G, σ = RelIso.refl G.Adj) →
      Module.finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {X : Matrix V V ℚ}

def GridsDetect (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ X ∈ squareDual G, (∀ S ∈ Diagonal.grids G, (gridMatrix S * X).trace = 0) → X ∈ edgeShifts G

lemma thin_grid_sum (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G)
    (p : X ∈ thinEdges G) : (gridMatrix S * X).trace = 0 := by
  obtain ⟨m,d,_,t⟩ := thin_characterization h p
  let f (b : G.Dart) := marker S b.fst * marker S b.snd * X b.fst b.snd
  have r (b : G.Dart) : f b + f (turn h b) + f (turn h (turn h b)) = 0 := by
    have u := grid_third h gs b.adj (tip_left h b) (tip_right h b)
    have v := grid_third h gs b.adj.symm (tip_right h b) (tip_left h b)
    have w := t b.adj (tip_left h b) (tip_right h b)
    have x : f (turn h (turn h b)) = marker S (tip h b) * marker S b.fst * X (tip h b) b.fst := by
      change marker S (turn h (turn h b)).fst * marker S (turn h (turn h b)).snd *
        X (turn h (turn h b)).fst (turn h (turn h b)).snd = _
      rw [turn_twice]
      rfl
    rw [x]
    change marker S b.fst * marker S b.snd * X b.fst b.snd +
      marker S b.snd * marker S (tip h b) * X b.snd (tip h b) + _ = 0
    rw [v,mul_comm (marker S (tip h b)),u,mul_comm (marker S b.snd)]
    linear_combination marker S b.fst * marker S b.snd * w
  have s : ∑ b, f b = 0 := by
    have q := rotation_sum (rotation h) f
    have z : (∑ b, (f b + f (rotation h b) + f (rotation h (rotation h b)))) = 0 :=
      sum_eq_zero fun b _ => r b
    linarith
  rw [trace_mul_comm,grid_trace]
  change (∑ b : G.Dart, marker S b.fst * marker S b.snd * X b.fst b.snd) = 0 at s
  rw [dart_totals G (fun i j => marker S i * marker S j * X i j)] at s
  rw [← s]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  symm
  refine Eq.trans (sum_subset (subset_univ _) fun j _ n => ?_)
    (sum_congr rfl fun j _ => by ring)
  have z : X i j = 0 := by
    by_cases e : i = j
    · exact e ▸ d i
    exact m.2 e fun a => n (by simpa using a)
  rw [z,mul_zero]

theorem grid_sum_shift (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G)
    (p : X ∈ edgeShifts G) : (gridMatrix S * X).trace = 0 := by
  obtain ⟨B,b,rfl⟩ := p
  have u := dual_center h b.2 (by
    obtain ⟨_,d,z,_⟩ := thin_characterization h b
    rw [close_total b.1]
    have a : B.trace = 0 := by simp [Matrix.trace,d]
    have e : (B * G.adjMatrix ℚ).trace = 0 :=
      sum_eq_zero fun i _ => by rw [diag_apply,_root_.SimpleGraph.mul_adjMatrix_apply,z i]
    rw [a,e,add_zero])
  rw [← shift_pairing,grid_shift h gs,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
    thin_grid_sum h gs b,side_trace b.1.1 u,smul_zero,add_zero]

theorem detected_periods (h : G.IsSRGWith 99 14 1 2) (d : GridsDetect G) :
    (Diagonal.grids G).card = Module.finrank ℚ (periodSpace G) + 1 := by
  let f : Matrix V V ℚ →ₗ[ℚ] (Diagonal.grids G → ℚ) :=
    LinearMap.pi fun S => (traceLinearMap V ℚ ℚ).comp (LinearMap.mulLeft ℚ (gridMatrix S.val))
  have k : squareDual G ⊓ LinearMap.ker f = edgeShifts G := by
    refine le_antisymm ?_ ?_
    · rintro X ⟨p,q⟩
      exact d X p fun S gs => congrFun (LinearMap.mem_ker.mp q) ⟨S,gs⟩
    intro X p
    refine ⟨(edge_shifts_radical h p).1,LinearMap.mem_ker.mpr ?_⟩
    funext S
    exact grid_sum_shift h S.property p
  have r := restrict_rank (squareDual G) f
  have m := ((squareDual G).map f).finrank_le
  rw [k] at r
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at m
  have c := centered_dual_rank h
  have t := trace_complement_dim ((edge_shifts_radical h).trans (radical_centered_dual h))
    (show centeredDual G ≤ symSpace V from fun _ p => p.1.1)
  have g := grid_period h
  unfold periodSpace at g ⊢
  omega

theorem detected_grid (h : G.IsSRGWith 99 14 1 2) (d : GridsDetect G) :
    (Diagonal.grids G).Nonempty :=
  card_pos.mp (by rw [detected_periods h d]; exact Nat.succ_pos _)

theorem free_not_detected (h : G.IsSRGWith 99 14 1 2) (e : Diagonal.grids G = ∅) :
    ∃ X ∈ squareDual G, X ∉ edgeShifts G := by
  by_contra! n
  have t := detected_grid h fun X p _ => n X p
  rw [e] at t
  exact not_nonempty_empty t

end Conway99.Correspondence
