module

public import Gromov.CurvedNonlinear.Tools.FiniteRows
public import Gromov.CurvedNonlinear.Tools.StableSupport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Gromov.CurvedNonlinear.Frontier
open Matrix
open scoped Classical

variable {n q d : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K}

abbrev Column (d : ℕ) (K : Type) := Fin d → K

abbrev Square (d : ℕ) (K : Type) := Matrix (Fin d) (Fin d) K

def columnD (D : Derivation ℚ K K) (x : Column d K) : Column d K := fun j => D (x j)

lemma columnD_add (D : Derivation ℚ K K) (x y : Column d K) :
    columnD D (x+y) = columnD D x + columnD D y := by
  ext j
  simp [columnD]

lemma columnD_smul (D : Derivation ℚ K K) (a : K) (x : Column d K) :
    columnD D (a • x) = D a • x + a • columnD D x := by
  ext j
  simp [columnD,Derivation.leibniz,add_comm,mul_comm]

lemma columnD_zero (D : Derivation ℚ K K) :
    columnD D (0 : Column d K) = 0 := by
  ext j
  simp [columnD]

structure RowFrame (p : Pol n q →+* K) (E : Fin n → Derivation ℚ K K)
    (W : Submodule (Pol n q) (Row n q)) (d : ℕ) where
  Y : Row n q →+ Column d K
  A : Fin n → Square d K
  scale : ∀ a w, Y (a • w) = p a • Y w
  zero : ∀ w ∈ W, Y w = 0
  full : Submodule.span K (Set.range (fun j : SymSlot n × List (Fin n) =>
    Y (baseWord q j.1 j.2))) = ⊤
  conn : ∀ i w, Y (Ambient.next q i w) = columnD (E i) (Y w) + A i *ᵥ Y w

lemma extended_closed (L : Extension.Horizontal p) (hw : System (horizontal q) (Ambient.next q) W)
    (i : Fin n) (w : RowS n K) (h : w ∈ extended p W) : nextS L.D i w ∈ extended p W := by
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨z,hz,rfl⟩ := h
    change Extension.prolong L i _ ∈ _
    rw [Extension.prolong_read]
    exact Submodule.subset_span ⟨_,hw.closed i z hz,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx ih =>
    rw [nextS_product]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)

def deviation (E : Fin n → Derivation ℚ K K) (i : Fin n)
    (π : RowS n K →ₗ[K] Column d K) : RowS n K →ₗ[K] Column d K where
  toFun w := π (nextS E i w) - columnD (E i) (π w)
  map_add' x y := by rw [map_add,map_add,map_add,columnD_add]; abel
  map_smul' a w := by
    simp only [nextS_product,map_add,map_smul,columnD_smul,RingHom.id_apply,smul_sub]
    abel

theorem row_frame (L : Extension.Horizontal p) (hw : System (horizontal q) (Ambient.next q) W)
    (B : (RowS n K ⧸ extended p W) ≃ₗ[K] Column d K) : Nonempty (RowFrame p L.D W d) := by
  let π := B.toLinearMap.comp (extended p W).mkQ
  have hz (x : RowS n K) (hx : x ∈ extended p W) : π x = 0 := by
    simp only [π,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]
  have he (i) : extended p W ≤ LinearMap.ker (deviation L.D i π) := by
    intro w h
    change π (nextS L.D i w) - columnD (L.D i) (π w) = 0
    rw [hz w h,hz _ (extended_closed L hw i w h),columnD_zero,sub_zero]
  let T (i : Fin n) :=
    ((extended p W).liftQ (deviation L.D i π) (he i)).comp B.symm.toLinearMap
  refine ⟨⟨π.toAddMonoidHom.comp (Extension.readRow p),fun i => LinearMap.toMatrix' (T i),
    ?_,?_,?_,?_⟩⟩
  · intro a w
    simp only [AddMonoidHom.comp_apply,Extension.read_smul,LinearMap.toAddMonoidHom_coe,map_smul]
  · intro w h
    exact hz _ (Submodule.subset_span ⟨w,h,rfl⟩)
  · apply eq_top_iff.mpr
    intro x _
    obtain ⟨w,rfl⟩ := B.surjective.comp (extended p W).mkQ_surjective x
    apply linear_cells π _ w
    intro s a _
    obtain ⟨l,hl⟩ := cell_word (q := q) s a
    apply Submodule.subset_span
    refine ⟨(s,l),?_⟩
    change π (Extension.readRow p (word (Ambient.next q) l (valueRow q s))) = _
    rw [← hl,cell,Extension.read_single,map_one]
  intro i w
  change π (Extension.readRow p (Ambient.next q i w)) =
    columnD (L.D i) (π (Extension.readRow p w)) +
      LinearMap.toMatrix' (T i) *ᵥ π (Extension.readRow p w)
  rw [← Extension.prolong_read L,LinearMap.toMatrix'_mulVec]
  have ht (x : RowS n K) : T i (π x) = deviation L.D i π x := by
    change (extended p W).liftQ _ (he i) (B.symm (B _)) = _
    rw [B.symm_apply_apply]
    rfl
  rw [ht]
  exact (add_sub_cancel _ _).symm

theorem positive_frame (hn : 0 < n) (hq : slots n < q) {P : Ideal (Pol n q)}
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (h : Maximal (admissible P) W)
    (he : RingHom.ker p = (scalars W).radical) (hf : Slice.Fractions p)
    (hd : ∀ i x, E i (p x) = p (horizontal q i x)) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (RowFrame p E W d) := by
  let L : Extension.Horizontal p := ⟨E,hd⟩
  let M := RowS n K ⧸ extended p W
  have : FiniteDimensional K M :=
    finite_row_space hn hq hp ht (he.trans_le (support hp h).2) h.1.2.1 L
  have h₀ : ¬∀ s, valueRow q s ∈ W :=
    fun ht' => hp.one_notMem (h.1.2.2 (show Clears W (valueRow q) 1 from fun s =>
      by rw [one_smul]; exact ht' s))
  obtain ⟨s,h₁⟩ := not_forall.mp h₀
  have hh : Nontrivial M := by
    refine ⟨Submodule.Quotient.mk (Extension.readRow p (valueRow q s)),0,fun h₂ => ?_⟩
    exact h₁ ((horizontal_contraction hp h he hf E (commute_extension hf commute hd)
      (RingHom.id _) rfl hd _).mp ((Submodule.Quotient.mk_eq_zero _).mp h₂))
  exact ⟨_,Module.finrank_pos (R := K) (M := M),
    row_frame L h.1.1 (Module.finBasis K M).equivFun⟩

abbrev Term (n : ℕ) := SymSlot n × List (Fin n)

def atTerm (q : ℕ) (u : Term n) := baseWord q u.1 u.2

def advance (i : Fin n) (u : Term n) : Term n := (u.1,i::u.2)

lemma term_step (i : Fin n) (u : Term n) :
    atTerm q (advance i u) = Ambient.next q i (atTerm q u) := rfl

def RowFrame.term (B : RowFrame p E W d) (u : Term n) := B.Y (atTerm q u)

lemma RowFrame.step (B : RowFrame p E W d) (i : Fin n) (u : Term n) :
    B.term (advance i u) = columnD (E i) (B.term u) + B.A i *ᵥ B.term u :=
  B.conn i (atTerm q u)

lemma frame_nonzero (B : RowFrame p E W d) (hd : 0 < d) :
    ∃ u j, B.term u j ≠ 0 := by
  by_contra! h
  have hl : Submodule.span K (Set.range B.term) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact (funext (h u))
  have hs : Submodule.span K (Set.range B.term) = ⊤ := B.full
  rw [hs] at hl
  have hh : (1 : Column d K) = 0 := (hl Submodule.mem_top)
  exact one_ne_zero (congrFun hh ⟨0,hd⟩ : (1:K) = 0)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
