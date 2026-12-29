module

public import CliffordTorus.ConeDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered.Cone

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

open scoped ContDiff
open Gromov.Jets Gromov.LocalDecomp Gromov.LocalDecomp.FlatGermThree
open Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Nash Gromov.Targets

variable {K : Type} [Field K] {p : Z →+* K}

theorem Sound.metric (S : Sound p) (i j : Axis) :
    sameJet D p (∑ k, D i (f k) * D j (f k)) (if j = i then 1 else 0) := by
  apply S.equal
  intro x
  simp only [map_sum,map_mul,d_f,apply_ite (ev x),map_one,map_zero,ev,sample_include,slope_read]
  simp only [eq_comm (a := j) (b := i)]
  exact congrFun (congrFun (coneTorus37Coord_flat x) i) j

theorem Sound.r_zero (S : Sound p) {e : Slot → K} (hf : ∀ k, traceAt D p e (f k) = 0) :
    traceAt D p e r = 0 := by
  have hh : sameJet D p (f 2) (C (Real.sqrt 3 / 2) * r) := by
    apply S.equal
    intro x
    rw [ev_f,map_mul,ev_r,ev,sample_C]
    rfl
  have he := (hh.trace e).symm.trans (hf 2)
  rw [trace_scale _ _ _ _ _ (fun i => d_C i _)] at he
  have hn : p (C (Real.sqrt 3 / 2)) ≠ 0 :=
    (map_ne_zero_iff _ (p.comp C).injective).mpr (by positivity)
  exact (mul_eq_zero.mp he).resolve_left hn

theorem Sound.first_plane (S : Sound p) : sameJet D p (r*(f 0+f 0)) (u*u-v*v) := by
  apply S.equal
  intro x
  simp only [map_add,map_sub,map_mul,ev_f,ev_u,ev_v,ev_r,coneTorus37Coord,invRhoReal]
  have hn := rhoReal_ne_zero x
  field_simp
  ring

theorem Sound.second_plane (S : Sound p) : sameJet D p (r*f 1) (u*v) := by
  apply S.equal
  intro x
  simp only [map_mul,ev_f,ev_u,ev_v,ev_r,coneTorus37Coord,invRhoReal]
  have hn := rhoReal_ne_zero x
  field_simp

theorem exclude {x : R 3} {J : Ideal (MvPolynomial Axis Z)}
    (hJ : JetPrime D (center x) J)
    (hm : ∀ c d : Slot → Fin 7 → Z, (∀ l j, ∑ k, c l k * D j (f k) = 0) →
      minor (fun k i => D i (f k)) (fun k i j => D i (D j (f k))) Sym2.mk c d ∈ J) : False := by
  obtain ⟨K,hK,q,hq,_⟩ := fraction_at J hJ.prime
  have : CharZero K := (RingHom.charZero_iff (q.comp (algebraMap ℚ _)).injective).mp inferInstance
  let p := q.comp (C : Z →+* MvPolynomial Axis Z)
  have hp (z) : q (C z) = p z := rfl
  have S := sound hJ q hq hp
  have hf (i j) : p (∑ k, D i (f k) * D j (f k)) = if j = i then 1 else 0 := by
    rw [(S.metric i j).1,apply_ite p,map_one,map_zero]
  have hd (i j l) : p (D i (∑ k, D j (f k) * D l (f k))) = 0 := by
    rw [(S.metric j l).2.1]
    split <;> simp
  obtain ⟨e,he,hg,ht⟩ := flat_kernel D (shift_commutes _) f q p hp
    (fun c d hc => RingHom.mem_ker.mp (by rw [hq]; exact hm c d hc)) hf hd
  obtain ⟨hu,hv,hw⟩ := cone_trace S.radial S.radius S.first_plane S.second_plane (S.r_zero ht)
    (by rw [trace_add,ht,add_zero]) (ht 1)
  have hsep := hJ.separated q hq p hp a b u v S.da S.db S.du S.dv S.nonzero S.distinct S.plane
  have hξ : (fun i => q (X i)) ≠ 0 := by
    obtain ⟨i,hi⟩ := hJ.direction
    exact fun hz => hi (hq ▸ (show X i ∈ RingHom.ker q from congrFun hz i))
  exact he (hsep.no_matrix hξ e (S.diagonal ht hu hv) hg (cone_form S.radius S.du S.dv hw))

end CliffordTorus.Ordered.Cone
end
