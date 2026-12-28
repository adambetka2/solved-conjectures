module

public import Gromov.CurvedNonlinear.Tools.ClosedLimit
public import Gromov.CurvedNonlinear.Tools.RealCenter

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries
open scoped Classical

variable {ι κ R F : Type} [Fintype ι] [Fintype κ] [CommRing R] [Algebra ℚ R]
    [Field F] [CharZero F] {p : R →+* F} {D : ι → Derivation ℚ R R}
    {Q P G : Ideal R} {l r : κ → ι} {b : ι → R} {h : R}

lemma initial_access (hd : Commutes D) (hq : Q.IsPrime) (hl : Q < G)
    (hG : G.IsPrime) (hh : h ∉ Q) : ∃ P, reachable Q G h P := by
  obtain ⟨K,hK,p,hp,hf⟩ := fraction_at Q hq
  have : CharZero K := (RingHom.charZero_iff (p.comp (algebraMap ℚ _)).injective).mp inferInstance
  have hm (m : ℕ) : Slice.taylor hd p h ^ m ∉ Q.map (Slice.taylor hd p) := by
    have hu : Q.map (Slice.taylor hd p) ≤ RingHom.ker constantCoeff := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      rw [Ideal.mem_comap,RingHom.mem_ker,Slice.taylor_const,← RingHom.mem_ker,hp]
      exact hx
    intro he
    have ha := RingHom.mem_ker.mp (hu he)
    rw [map_pow,Slice.taylor_const] at ha
    exact pow_ne_zero m (show p h ≠ 0 from fun e => hh (by rw [← hp];exact e)) ha
  obtain ⟨B,hB,v,t,k,ha,hb⟩ := controlled_point hd hf (hp.symm ▸ hl) hm
  obtain ⟨Z,hZ,hz,hl',ha'⟩ := advance_center hG ha hb
  exact ⟨Z,hZ,hp ▸ hz.le,hl',ha'⟩

theorem maximal_access (hd : Commutes D) (hm : maximalBracket D l r Q G)
    (hG : G.IsPrime) (hn : normalSystem D Q b h) (hl : Q < G) :
    accessible Q G h := by
  obtain ⟨Y,hY⟩ := initial_access hd hm.1 hl hG hn.2.1
  obtain ⟨P,hP⟩ := largest_accessible hY
  obtain ⟨hp,hq,hl',ha⟩ := hP.1
  rcases hl'.eq_or_lt with rfl|hs
  · exact ha
  obtain ⟨K,hK,p,hp',hf⟩ := fraction_at P hp
  have : CharZero K := (RingHom.charZero_iff (p.comp (algebraMap ℚ _)).injective).mp inferInstance
  rw [← hp'] at ha hl' hs hq
  have he := accessible_position hm hn hd hf ha hl'
  have hu (m : ℕ) : Slice.taylor hd p h ^ m ∉ Q.map (Slice.taylor hd p) := by
    rw [← map_pow]
    intro hx
    exact hn.2.1 (hm.1.mem_of_pow_mem m (show h^m ∈ Q from
      he ▸ (show h^m ∈ (Q.map (Slice.taylor hd p)).comap (Slice.taylor hd p) from hx)))
  obtain ⟨B,hB,v,t,k,ha',hb⟩ := controlled_point hd hf hs hu
  obtain ⟨Z,hZ,hz,hg,hz'⟩ := advance_center hG ha' hb
  rw [hp'] at hz hq
  exact False.elim (hz.not_ge (hP.2 ⟨hZ,hq.trans hz.le,hg,hz'⟩ hz.le))

theorem bracket_position (hd : Commutes D) (hm : maximalBracket D l r Q (RingHom.ker p))
    (hf : Slice.Fractions p) :
    (Q.map (Slice.taylor hd p)).comap (Slice.taylor hd p) = Q := by
  obtain ⟨b,h,hn⟩ := normal_system D hm.1
  rcases hm.2.2.1.eq_or_lt with he|hl
  · refine le_antisymm ?_ (fun _ hx => Ideal.mem_map_of_mem _ hx)
    have hu : Q.map (Slice.taylor hd p) ≤ RingHom.ker constantCoeff := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      rw [Ideal.mem_comap,RingHom.mem_ker,Slice.taylor_const,← RingHom.mem_ker,← he]
      exact hx
    intro f hx
    rw [he,RingHom.mem_ker,← Slice.taylor_const hd]
    exact hu hx
  exact accessible_position hm hn hd hf
    (maximal_access hd hm (RingHom.ker_isPrime _) hn hl) le_rfl

theorem bracket_point (hd : Commutes D) (hm : maximalBracket D l r Q (RingHom.ker p))
    (hf : Slice.Fractions p) :
    ∃ (L : Type) (_ : Field L) (π : MvPowerSeries ι F →+* L),
      RingHom.ker (π.comp (Slice.taylor hd p)) = Q := by
  let T := Slice.taylor hd p
  have := hm.1
  obtain ⟨Y,hY,hp,hq⟩ := Ideal.exists_ideal_comap_le_prime Q (Q.map T)
    (bracket_position hd hm hf).le
  obtain ⟨L,hL,π,hπ,_⟩ := fraction_at Y hp
  refine ⟨L,hL,π,?_⟩
  change (RingHom.ker π).comap T = Q
  rw [hπ]
  exact le_antisymm hq (Ideal.map_le_iff_le_comap.mp hY)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
