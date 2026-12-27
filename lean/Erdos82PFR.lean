import Erdos82
import PFR.TorsionEndgame
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Section 7. The bounded torsion input and its consequences

The proof of torsion_PFR comes from the bundled, unmodified PFR project
modules. See PFR-LICENSE.txt and the revision recorded in README.md.
-/

namespace Erdos82.Rows
open Finset Real Exposure
open scoped Classical
noncomputable section

theorem torsion_cover {Q : ℕ} (hQ : 2 ≤ Q) : Cover Q (torsionCost Q) := by
  apply cover_of_translates Q
  intro G _ _ ht A K hA hsize
  exact torsion_PFR hQ ht hA hsize

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {B τ l δ : ℝ} {Q b u : ℕ}

theorem row_lemma (hq : 3 ≤ Q)
    (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hB : 0 ≤ B)
    (hb : rowLength (torsionCost Q) B δ τ ≤ b) (hn : rowFloor Q b (torsionCost Q) B δ τ l ≤ U.card)
    (hu₀ : b ≤ 2*u) (hu₁ : u ≤ b) (μ : Cut.Law (Fin u → V)) (hs : On U μ.wt)
    (ha : ∀ Y, μ.wt Y ≤ atomLimit B b u U.card) :
    let c := rowThreshold Q b (torsionCost Q) B δ l
    0 < c ∧ ((U.filter fun x => ¬ RowGood G μ x c τ Q).card:ℝ) ≤
      exp ((1-δ/64)*log U.card) := by
  exact row_of_cover (torsion_cover (by omega : 2 ≤ Q)) (torsionCost_one Q)
    hq hm hd hd' hl hu ht ht' hB hb hn hu₀ hu₁ μ hs ha

end
end Erdos82.Rows

namespace Erdos82.Rows.Groups
open Finset Bias Real Exposure
open scoped Classical
noncomputable section

variable {Ω V M I S H : Type} [Fintype Ω] [Fintype M] [Fintype I] [DecidableEq I]
  [Fintype V] [Fintype H] (μ : Cut.Law Ω) (v : Ω → V) (mark : Ω → M)
  {G : SimpleGraph V} {U : Finset V} (R : Survey I V S) (ν : I → Cut.Law V)
  {b Q : H → ℕ} {B ξ η γ c τ ρ δ l : ℝ}

theorem core_lemma
    (hq : ∀ g, 3 ≤ Q g)
    (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ g, rowLength (torsionCost (Q g)) (B+4) δ τ ≤ b g)
    (hn : ∀ g, rowFloor (Q g) (b g) (torsionCost (Q g)) (B+4) δ τ l ≤ U.card)
    (hc : ∀ g, c ≤ rowThreshold (Q g) (b g) (torsionCost (Q g)) (B+4) δ l)
    (hv : ∀ i x, 0 < (ν i).wt x → x ∈ U) (ha : ∀ i x, (ν i).wt x ≤ rate U.card η)
    (hs : ∀ g, Setup μ v (b g) U.card B η ξ ρ γ) (hs' : ∀ t, 0 < μ.wt t → v t ∈ U)
    (he : η ≤ (δ/64)/10)
    (hcount : ∀ g, R.count (b g) ≤ exp ((δ/64)/8 * log U.card))
    (hgroups : Fintype.card H ≤ exp ((δ/64)/12 * log U.card)) :
    probability (independent ν) (fun X => ∃ g,
      excessive μ v mark G R (b g) U.card (Q g) B ξ γ c τ (retain U.card ((δ/64)/3)) X) ≤
      retain U.card ((δ/64)/3) := by
  exact core_probability μ v mark R ν (fun g => torsion_cover (by have := hq g; omega))
    hq hm hd hd' hl hu ht ht' hB hb hn hc hv ha hs hs' he hcount hgroups

end
end Erdos82.Rows.Groups

/-! # The general translate theorem and the energy lemma from Section 2 -/

namespace Erdos82.Rows
open Finset Real
open scoped Classical Pointwise
noncomputable section

theorem bounded_torsion_cover {Q : ℕ} (hQ : 2 ≤ Q)
    {G : Type} [AddCommGroup G] (hG : ∀ x : G, Q • x = 0)
    (A : Set G) (K : ℝ) (hf : A.Finite) (ha : A.Nonempty)
    (hd : (Nat.card (A+A):ℝ) ≤ K * A.ncard) :
    ∃ (H : AddSubgroup G) (c : Set G), (H : Set G).Finite ∧ c.Finite ∧
      (Nat.card c:ℝ) ≤ (2*K) ^ (257*Q^3) ∧ (H : Set G).ncard ≤ A.ncard ∧ A ⊆ c + H := by
  refine ambient_cover hQ ?_ hG A K hf ha hd
  intro G _ _ ht B r hb hr
  exact torsion_PFR hQ ht hb hr

theorem energy_lemma {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {Q : ℕ} {R : ℝ} (A : Finset G) (hq : 3 ≤ Q) (ht : ∀ x : G, Q • x = 0)
    (ha : 0 < A.card) (hr : 1 ≤ R)
    (he : (A.card:ℝ)^3 / R ≤ ∑ d : G, (((A ×ˢ A).filter (fun z => z.1 - z.2 = d)).card:ℝ)^2) :
    ∃ (H : AddSubgroup G) (z : G ⧸ H), Nat.card H ≤ A.card ∧
      (A.card:ℝ)/(2*R)^(30000000*Q^3:ℕ) ≤ fibreCount A H z ∧
      (Nat.card H:ℝ)/(2*R)^(30000000*Q^3:ℕ) ≤ fibreCount A H z :=
  coset_energy A (torsion_cover (by omega : 2 ≤ Q)) (by omega) ht ha hr he

end
end Erdos82.Rows

/-! # Unconditional statements for the original graph problem -/

namespace Erdos82

theorem uniform_rows : Exposure.UniformRows :=
  Exposure.uniform_from_cover (fun _ h => Rows.torsion_cover h)

theorem construction : Exposure.Construction :=
  Exposure.construction_of_rows uniform_rows

/-- Lemma 3.1 with the fixed and the uniform quantitative bounds. -/
theorem lemma31 : FixedAvoid ∧ QuantitativeAvoid :=
  Exposure.lemma31_of_rows uniform_rows

theorem fixed_avoidance : FixedAvoid := lemma31.1

theorem quantitative_avoidance : QuantitativeAvoid := lemma31.2

theorem paper :
    MainTheorem ∧ AllPrescribed ∧ RamseyLists ∧ CorollarySizes ∧ FullUniform ∧ ErdosQuestion :=
  Exposure.paper_of_rows uniform_rows

/-- Theorem 1.1. -/
theorem main_theorem : MainTheorem := paper.1

theorem all_prescribed : AllPrescribed := paper.2.1

/-- Theorem 1.2. -/
theorem ramsey_lists : RamseyLists := paper.2.2.1

/-- Corollary 1.3. -/
theorem corollary_sizes : CorollarySizes := paper.2.2.2.1

/-- Theorem 1.4, including the last assertion for Ramsey graphs. -/
theorem full_uniform : FullUniform := paper.2.2.2.2.1

theorem sharp_bound : SharpBound :=
  sharp_of_uniform (uniform_of_quantitative quantitative_avoidance)

theorem subexponential : Subexponential :=
  subexponential_of_fixed_avoid fixed_avoidance

/-- The question with an arbitrary positive constant and a sufficiently large graph. -/
theorem erdos82 : ErdosQuestion := paper.2.2.2.2.2

theorem erdos82_explicit :
    ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      ∃ k : ℕ, C * Real.log n ≤ (k : ℝ) ∧ HasOrder G k := erdos82

theorem sharp_explicit :
    ∃ h : ℕ, 1 ≤ h ∧ ∀ᶠ t : ℕ in Filter.atTop,
      Real.log (Nt t) ≤ (t : ℝ) / iterLog h t + 1 / (t : ℝ) :=
  sharp_explicit_of_uniform (uniform_of_quantitative quantitative_avoidance)

open scoped Classical in
theorem regular_induced_subgraph :
    ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      ∃ (S : Finset (Fin n)) (d : ℕ), C * Real.log n ≤ (S.card:ℝ) ∧
        ∀ v : ↥S, (G.induce (S : Set (Fin n))).degree v = d := by
  intro C hc
  filter_upwards [erdos82_explicit C hc] with n hn
  intro G
  obtain ⟨k,hk,S,d,hs,hd⟩ := hn G
  exact ⟨S,d,hs.symm ▸ hk,hd⟩

end Erdos82

/-! # Additional statements in Section 7 -/

section DualExactScorePart

/-!
# Section 7. Orthogonality on a translated subgroup
-/

namespace Erdos82.Rows.Dual
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X]

theorem fibre_character (H : AddSubgroup X) (a : X ⧸ H) (ψ φ : AddChar X ℂ) :
    (∑ x ∈ fibre H a, ((ψ-φ) x).re) ≤
      if ∀ x ∈ H, ψ x = φ x then (Nat.card H:ℝ) else 0 := by
  split
  · have hh := sum_le_sum (s := fibre H a) (fun x _ =>
      (Complex.re_le_norm ((ψ-φ) x)).trans_eq (char_unit _ _))
    rwa [sum_const,nsmul_eq_mul,mul_one,fibre_card] at hh
  · next hn =>
    push Not at hn
    obtain ⟨x,hx,hx'⟩ := hn
    have hdiff : (ψ-φ) x ≠ 1 := by
      have hφ : φ x ≠ 0 := by
        intro he
        have hu := char_unit φ x
        rw [he,norm_zero] at hu
        norm_num at hu
      rw [AddChar.sub_apply',Ne,div_eq_one_iff_eq hφ]
      exact hx'
    have he : (∑ z ∈ fibre H a, (ψ-φ) z) * (ψ-φ) x =
        (∑ z ∈ fibre H a, (ψ-φ) z) := by
      rw [sum_mul]
      simp only [← AddChar.map_add_eq_mul]
      apply Complex.ext
      · rw [Complex.re_sum,Complex.re_sum]
        exact fibre_shift H a x hx (fun z => ((ψ-φ) z).re)
      · rw [Complex.im_sum,Complex.im_sum]
        exact fibre_shift H a x hx (fun z => ((ψ-φ) z).im)
    have hz : (∑ z ∈ fibre H a, (ψ-φ) z) = 0 := by
      apply Classical.byContradiction
      intro hn
      exact hdiff (mul_left_cancel₀ hn (he.trans (mul_one _).symm))
    rw [← Complex.re_sum,hz,Complex.zero_re]

theorem column_agreement (ν : Cut.Law Y) (v : Y → AddChar X ℂ)
    {H : AddSubgroup X} {r : ℝ} (hh : high H (powerScore ν v) r) :
    ∃ y, exp (-r) ≤ probability ν (fun z => ∀ x ∈ H, v y x = v z x) := by
  obtain ⟨a,ha⟩ := hh
  have he : (Nat.card H:ℝ)*exp (-r) ≤ mean ν (fun y =>
      (Nat.card H:ℝ)*probability ν (fun z => ∀ x ∈ H, v y x = v z x)) := by
    apply ha.trans
    simp_rw [powerScore_eq,sum_mean]
    apply mean_mono
    intro y
    unfold mean probability
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    apply (mul_le_mul_of_nonneg_left (fibre_character H a (v y) (v z)) (ν.nn _)).trans
    split <;> simp [mul_comm]
  have hn : (univ : Finset Y).Nonempty := by
    by_contra! h
    have ht := ν.total
    rw [h,sum_empty] at ht
    norm_num at ht
  obtain ⟨y,_,hy⟩ := exists_max_image univ
    (fun y => probability ν (fun z => ∀ x ∈ H, v y x = v z x)) hn
  refine ⟨y,?_⟩
  have h₀ : 0 < (Nat.card H:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  apply le_of_mul_le_mul_left _ h₀
  exact he.trans ((mean_mono ν (fun x => mul_le_mul_of_nonneg_left (hy x (mem_univ _))
    h₀.le)).trans_eq (mean_const ν _))

end
end Erdos82.Rows.Dual

end DualExactScorePart

section DualExactLevelPart

/-!
# Section 7. Pigeonholing the two separate character values
-/

namespace Erdos82.Rows.Dual
open Finset Polynomial
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] {Q : ℕ}

omit [Fintype X] in
theorem root_mem (hq : 0 < Q) (ht : ∀ x : X, Q • x = 0) (ψ : AddChar X ℂ) (x : X) :
    ψ x ∈ nthRootsFinset Q (1:ℂ) := by
  rw [mem_nthRootsFinset hq,← ψ.map_nsmul_eq_pow,ht,ψ.map_zero_eq_one]

theorem root_level (hq : 0 < Q) (μ : Cut.Law Y) (A : Finset Y) (f : Y → ℂ)
    (hf : ∀ y, f y ∈ nthRootsFinset Q (1:ℂ)) :
    ∃ B : Finset Y, B ⊆ A ∧ (∑ y ∈ A, μ.wt y)/Q ≤ ∑ y ∈ B, μ.wt y ∧
      ∀ y ∈ B, ∀ z ∈ B, f y = f z := by
  let R := nthRootsFinset Q (1:ℂ)
  have hr : R.Nonempty := ⟨1,one_mem_nthRootsFinset hq⟩
  let m (z : ℂ) := ∑ y ∈ A.filter (fun y => f y = z), μ.wt y
  obtain ⟨z,_,hz⟩ := exists_max_image R m hr
  refine ⟨_,filter_subset (fun y => f y = z) A,?_,fun y hy w hw =>
    (mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm⟩
  have hh : ∑ z ∈ R, m z = ∑ y ∈ A, μ.wt y := by
    simp only [m,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp [hf y,R]
  have hc : R.card ≤ Q := by
    rw [show R = (nthRoots Q (1:ℂ)).toFinset from nthRootsFinset_def _ _]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  rw [div_le_iff₀' (Nat.cast_pos.mpr hq),← hh]
  apply (sum_le_sum hz).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sum_nonneg fun _ _ => μ.nn _)

theorem fibre_sub (H : AddSubgroup X) (a : X ⧸ H) {x z : X}
    (hx : x ∈ fibre H a) (hz : z ∈ fibre H a) : x-z ∈ H := by
  have hh : QuotientAddGroup.mk' H (x-z) = 0 := by
    rw [map_sub,(mem_filter.mp hx).2,(mem_filter.mp hz).2,sub_self]
  rwa [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk'] at hh

theorem constant_rectangle (hq : 0 < Q) (ht : ∀ x : X, Q • x = 0)
    (μ : Cut.Law X) (ν : Cut.Law Y) (v : Y → AddChar X ℂ)
    (H : AddSubgroup X) (a : X ⧸ H) (y : Y) {r : ℝ}
    (ha : r ≤ (push μ (QuotientAddGroup.mk' H)).wt a)
    (hy : r ≤ probability ν (fun z => ∀ x ∈ H, v y x = v z x)) :
    ∃ (B : Finset X) (D : Finset Y) (c : ℂ), r/Q ≤ ∑ x ∈ B, μ.wt x ∧
      r/Q ≤ ∑ z ∈ D, ν.wt z ∧ ∀ x ∈ B, ∀ z ∈ D, v z x = c := by
  obtain ⟨x₀,h₀⟩ := QuotientAddGroup.mk'_surjective H a
  have hx₀ : x₀ ∈ fibre H a := mem_filter.mpr ⟨mem_univ _,h₀⟩
  let T := univ.filter fun z => ∀ x ∈ H, v y x = v z x
  obtain ⟨B,hB,hb,hb'⟩ := root_level hq μ (fibre H a) (v y) (root_mem hq ht _)
  obtain ⟨D,hD,hd,hd'⟩ := root_level hq ν T (fun z => v z x₀) (fun z => root_mem hq ht _ _)
  have hc : r ≤ ∑ x ∈ fibre H a, μ.wt x := by
    rw [fibre,sum_filter]
    apply ha.trans
    unfold push
    exact sum_le_sum fun x _ => by
      by_cases h : QuotientAddGroup.mk' H x = a <;> simp only [h,ite_true,ite_false,le_refl]
  have he : r ≤ ∑ z ∈ T, ν.wt z := by
    unfold T
    rw [sum_filter]
    apply hy.trans
    unfold probability
    exact sum_le_sum fun z _ => by
      by_cases h : ∀ x ∈ H, v y x = v z x
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h]
  obtain ⟨x₁,h₁⟩ := (show ∃ x : X, B.Nonempty → x ∈ B by
    by_cases h : B.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨x₀,fun h' => (h h').elim⟩)
  obtain ⟨y₁,h₂⟩ := (show ∃ z : Y, D.Nonempty → z ∈ D by
    by_cases h : D.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨y,fun h' => (h h').elim⟩)
  refine ⟨B,D,v y (x₁-x₀)*v y₁ x₀,(div_le_div_of_nonneg_right hc (by positivity)).trans hb,
    (div_le_div_of_nonneg_right he (by positivity)).trans hd,?_⟩
  intro x hx z hz
  have hh := (mem_filter.mp (hD hz)).2 (x-x₀) (fibre_sub H a (hB hx) hx₀)
  have h₃ : v y (x-x₀) = v y (x₁-x₀) := by
    rw [char_difference,char_difference,hb' x hx x₁ (h₁ ⟨x,hx⟩)]
  have h₄ : v z x₀ = v y₁ x₀ := hd' z hz y₁ (h₂ ⟨z,hz⟩)
  calc
    _ = v z (x-x₀)*v z x₀ := by rw [← AddChar.map_add_eq_mul,sub_add_cancel]
    _ = _ := by rw [← hh,h₃,h₄]

end
end Erdos82.Rows.Dual

end DualExactLevelPart

section DualExactThresholdPart

/-!
# Section 7. A logarithmic number of difference steps
-/

namespace Erdos82.Rows.Dual
open Finset Real
open scoped Classical
noncomputable section

def biasCost (c : ℝ) := max 10 (log (2/c^2))

theorem biasCost_bound {c : ℝ} (hc : 0 < c) : 2*exp (-(biasCost c)) ≤ c^2 := by
  have h : 2/c^2 ≤ exp (biasCost c) :=
    (log_le_iff_le_exp (by positivity)).mp (le_max_right _ _)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact (div_le_iff₀' (by positivity)).mp h

set_option maxHeartbeats 600000 in
theorem difference_scale {B d : ℝ} (hB : 10 ≤ B) (hd : 16*B ≤ log d) (hd' : 0 < d) :
    let n := ⌊log d/8⌋₊
    let L := 128*(d/log d)
    100 ≤ L ∧ 16*4^n*B ≤ L ∧ d < n*(L/2) := by
  intro n L
  have hl : 0 < log d := by linarith
  have hp := log_le_self hd'.le
  have hn : (n:ℝ) ≤ log d/8 := Nat.floor_le (by positivity)
  have hn' : log d/8 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : (1:ℝ) ≤ d/log d := (one_le_div hl).mpr hp
  have h₁ : 4^(n:ℕ) ≤ exp (log d/2) := by
    have h : (4:ℝ) ≤ exp 4 := by linarith only [add_one_le_exp 4]
    apply (pow_le_pow_left₀ (by norm_num) h n).trans
    rw [← exp_nat_mul,exp_le_exp]
    linarith
  have h₂ : (log d)^2 ≤ 16*exp (log d/2) := by
    have h := add_one_le_exp (log d/4)
    have hh := pow_le_pow_left₀ (a := log d/4) (by positivity) (show log d/4 ≤ exp (log d/4)
      by linarith) 2
    rw [sq (exp _),← exp_add,show log d/4+log d/4=log d/2 by ring] at hh
    linarith only [hh]
  have h₃ : exp (log d/2)*exp (log d/2) = d := by rw [← exp_add,add_halves,exp_log hd']
  refine ⟨by unfold L; linarith,?_,?_⟩
  · unfold L
    rw [← mul_div_assoc,le_div_iff₀ hl]
    have hh : B*log d ≤ exp (log d/2) := by
      linarith only [h₂,mul_le_mul_of_nonneg_right hd hl.le]
    have hn₀ : 0 ≤ B := by linarith
    have h := mul_le_mul h₁ hh (by positivity) (exp_pos _).le
    linarith only [h,h₃,hd']
  · rw [show (n:ℝ)*(L/2) = 64*n*d/log d by unfold L; ring,lt_div_iff₀ hl]
    have h : log d < 64*n := by linarith
    linarith only [mul_lt_mul_of_pos_right h hd']

variable {X : Type} [Fintype X] (μ : Cut.Law X) {F : X → ℝ} {a : ℝ}

theorem above_mean (hF : ∀ x, F x ≤ 1) (ha : 0 ≤ a) (hh : 2*a ≤ mean μ F) :
    a ≤ probability μ (fun x => a ≤ F x) := by
  have h : mean μ F ≤ ∑ x, (a*μ.wt x + if a ≤ F x then μ.wt x else 0) := by
    apply sum_le_sum
    intro x _
    split
    · exact (mul_le_of_le_one_right (μ.nn x) (hF x)).trans
        (le_add_of_nonneg_left (mul_nonneg ha (μ.nn _)))
    · next hn =>
        rw [add_zero,mul_comm]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hn) (μ.nn x)
  rw [sum_add_distrib,← mul_sum,μ.total,mul_one] at h
  exact le_trans (show a ≤ ∑ x, if a ≤ F x then μ.wt x else 0 by linarith)
    (sum_le_sum fun x _ => by by_cases hx : a ≤ F x <;> simp [hx])

end
end Erdos82.Rows.Dual

end DualExactThresholdPart

section DualExactOrthogonalPart

/-! # The second Fourier moment of a finite probability law -/

namespace Erdos82.Rows.Dual
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {X : Type} [Fintype X] [AddCommGroup X]

def moment (μ : Cut.Law X) (k : ℕ) :=
  (∑ ψ : AddChar X ℂ, ‖cmean μ ψ‖ ^ k) / (Fintype.card X : ℝ)

theorem character_pair (x y : X) :
    (∑ ψ : AddChar X ℂ, (ψ x * conj (ψ y)).re) =
      if y = x then (Fintype.card X : ℝ) else 0 := by
  simp only [← char_difference,← Complex.re_sum,AddChar.sum_apply_eq_ite,sub_eq_zero]
  by_cases h : y = x
  · simp [h]
  · simp [h,Ne.symm h]

theorem moment_two (μ : Cut.Law X) : moment μ 2 = Rows.collision μ := by
  rw [moment,div_eq_iff (by positivity),Rows.collision,sum_mul]
  simp only [cmean_pair,mean]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,sum_comm]
  simp only [← mul_sum,character_pair]
  simp [sq,mul_assoc]

end
end Erdos82.Rows.Dual

end DualExactOrthogonalPart

section DualExactPart

/-!
# Section 7. A constant rectangle for arbitrary laws on a group and its dual

For d = log |X| and log d ≥ 16 max(10, log(2/c²)), both lower bounds
have the form exp(-K d/log d). In particular the fourth-root and log terms
in the manuscript can both be absorbed into the same explicit estimate.
-/

namespace Erdos82.Rows.Dual
open Finset Real
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] {C c d : ℝ} {Q : ℕ}

def rectangleConstant (C : ℝ) (Q : ℕ) := 128*(500*C+3)+Q

theorem rectangle_scale (C : ℝ) (Q : ℕ) (hq : 0 < Q) (hd : 1 < d) :
    exp (-(rectangleConstant C Q)*(d/log d)) ≤
      exp (-(cost C (128*(d/log d)))) / Q := by
  have hl := log_pos hd
  have hu : 1 ≤ d/log d := (one_le_div hl).mpr (log_le_self (by linarith))
  rw [le_div_iff₀ (Nat.cast_pos.mpr hq)]
  have hq' : (Q:ℝ) ≤ exp Q := by linarith only [add_one_le_exp (Q:ℝ)]
  apply (mul_le_mul_of_nonneg_left hq' (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,rectangleConstant,cost]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) Q)]

set_option maxHeartbeats 1000000 in
theorem character_rectangle (hcv : Cover Q C) (hC : 1 ≤ C) (hq : 0 < Q)
    (ht : ∀ x : X, Q • x = 0) (μ : Cut.Law X) (ν : Cut.Law Y) (v : Y → AddChar X ℂ)
    (hc : 0 < c) (hb : c ≤ ‖cmean μ (fun x => cmean ν (fun y => v y x))‖)
    (hx : d = log (Nat.card X)) (hd : 16*biasCost c ≤ log d) :
    ∃ (B : Finset X) (D : Finset Y) (z : ℂ),
      exp (-(rectangleConstant C Q)*(d/log d)) ≤ ∑ x ∈ B, μ.wt x ∧
      exp (-(rectangleConstant C Q)*(d/log d)) ≤ ∑ y ∈ D, ν.wt y ∧
      ∀ x ∈ B, ∀ y ∈ D, v y x = z := by
  let b := biasCost c
  let n := ⌊log d/8⌋₊
  let L := 128*(d/log d)
  let F := powerScore ν v
  have hF : Score F := powerScore_valid ν v
  have h₀ : 10 ≤ b := le_max_left _ _
  have h₁ : 0 < log d := by linarith only [hd,show 10 ≤ biasCost c from h₀]
  have h₂ : 0 ≤ d := by rw [hx]; exact log_natCast_nonneg _
  have h₃ : 1 < d := by linarith only [h₁,log_le_self h₂,hd,show 10 ≤ biasCost c from h₀]
  obtain ⟨hl,hl',hn⟩ := difference_scale h₀ hd (zero_lt_one.trans h₃)
  have hg : (Nat.card X:ℝ) < exp (0+n*(L/2)) := by
    rw [zero_add,← log_lt_iff_lt_exp (Nat.cast_pos.mpr Nat.card_pos),← hx]
    exact hn
  let P (x) := exp (-b) ≤ F x
  have hh : 2*exp (-b) ≤ mean μ F :=
    (biasCost_bound hc).trans ((pow_le_pow_left₀ hc.le hb 2).trans (cmean_square μ _))
  have hp := above_mean μ hF.unit (exp_pos _).le hh
  have hp' : 0 < probability μ P := (exp_pos _).trans_le hp
  let ω := trim μ P hp'
  have hf (x) : 0 < ω.wt x → exp (-b) ≤ F x := fun hy => trim_mem _ _ hp' hy
  have hk (x) : ω.wt x ≤ exp (-0) := by
    rw [neg_zero,exp_zero]
    exact (single_le_sum (f := ω.wt) (fun y _ => ω.nn y) (mem_univ _)).trans_eq ω.total
  obtain ⟨H,hH,a,ha⟩ := iterate hcv hC ht hF ω n h₀ hl hl' hf hk hg
  obtain ⟨y,hy⟩ := column_agreement ν v hH
  have hm : exp (-(cost C L)) ≤ (push μ (QuotientAddGroup.mk' H)).wt a := by
    apply le_trans _ (push_le μ ω (QuotientAddGroup.mk' H) (trim_le μ P hp' hp) a)
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
    rw [← exp_add,exp_le_exp,cost]
    change 16*4^n*b ≤ L at hl'
    change 100 ≤ L at hl
    linarith
  obtain ⟨B,D,z,hb',hd',hz⟩ := constant_rectangle hq ht μ ν v H a y hm hy
  have hr := rectangle_scale C Q hq h₃
  exact ⟨B,D,z,hr.trans hb',hr.trans hd',hz⟩

/-- The duality lemma with explicit constants for the canonical pairing. -/
theorem exact_duality (hcv : Cover Q (torsionCost Q)) (hq : 3 ≤ Q)
    (ht : ∀ x : X, Q • x = 0) (μ : Cut.Law X) (ν : Cut.Law (AddChar X ℂ))
    (hc : 0 < c) (hb : c ≤ ‖∑ x, (μ.wt x:ℂ) * ∑ ψ, (ν.wt ψ:ℂ) * ψ x‖)
    (hx : d = log (Nat.card X)) (hd : 16*biasCost c ≤ log d) :
    let K := rectangleConstant (torsionCost Q) Q
    ∃ (B : Finset X) (D : Finset (AddChar X ℂ)) (z : ℂ),
      exp (-K*(d/log d)) ≤ ∑ x ∈ B, μ.wt x ∧
      exp (-K*(d/log d)) ≤ ∑ ψ ∈ D, ν.wt ψ ∧
      ∀ x ∈ B, ∀ ψ ∈ D, ψ x = z :=
  character_rectangle hcv (torsionCost_one _) (by omega) ht μ ν id hc hb hx hd

end
end Erdos82.Rows.Dual

end DualExactPart

section DualExactMomentPart

/-!
# Section 7. Fourier moments as collision probabilities of independent sums
-/

namespace Erdos82.Rows.Dual
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [AddCommGroup X]

theorem cmean_convolution (μ ν : Cut.Law X) (ψ : AddChar X ℂ) :
    cmean (convolution μ ν) ψ = cmean μ ψ * cmean ν ψ := by
  have he : cmean (convolution μ ν) ψ =
      cmean μ (fun x => cmean ν (fun y => ψ (x+y))) := by
    apply Complex.ext
    · simp only [re_cmean,mean]
      exact conv_mean μ ν (fun z => (ψ z).re)
    · simp only [im_cmean,mean]
      exact conv_mean μ ν (fun z => (ψ z).im)
  rw [he]
  unfold cmean
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by simp only [ψ.map_add_eq_mul]; ring

theorem cmean_sums (μ : Cut.Law X) (ψ : AddChar X ℂ) (k : ℕ) :
    cmean (sums μ k) ψ = cmean μ ψ ^ k := by
  induction k with
  | zero =>
    unfold cmean
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [sums]
    · intro x _ hx
      simp [sums,hx]
  | succ k ih => rw [sums,cmean_convolution,ih,pow_succ']

theorem moment_even (μ : Cut.Law X) (k : ℕ) :
    moment μ (k*2) = Rows.collision (sums μ k) := by
  rw [← moment_two,moment,moment]
  simp only [cmean_sums,norm_pow,pow_mul]

theorem moment_to_atom (μ : Cut.Law X) (k : ℕ) :
    ∃ x, moment μ (k*2) ≤ (sums μ k).wt x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (sums μ k).wt ⟨0,mem_univ _⟩
  refine ⟨x,?_⟩
  rw [moment_even]
  exact collision_bound _ (fun y => hx y (mem_univ _))

end
end Erdos82.Rows.Dual

end DualExactMomentPart

section RowExactQuotientPart

/-!
# Section 7. A large coset from the dyadic Fourier moment
-/

namespace Erdos82.Rows
open Finset Real
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
  {C B : ℝ} {k Q : ℕ}

theorem coset_from_push (μ : Cut.Law X) (φ : X →+ Y) (a : Y)
    (ha : 0 < (push μ φ).wt a) :
    ∃ z, (push μ φ).wt a = probability μ (fun x => x-z ∈ φ.ker) := by
  have hr : ∃ z, φ z = a := by
    by_contra! h
    simp [push,h] at ha
  obtain ⟨z,rfl⟩ := hr
  refine ⟨z,?_⟩
  unfold probability push
  exact sum_congr rfl fun x _ => by simp [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]

theorem dyadic_loss (hB : 0 ≤ B) (hk : 8 ≤ k) :
    B / (((k-1)/4:ℕ):ℝ)^2 + 1 ≤ 64*(B/(k:ℝ)^2+1) := by
  let m := (k-1)/4
  have hm : 1 ≤ m := by unfold m; omega
  have hk' : (k:ℝ) ≤ 8*m := by exact_mod_cast (show k ≤ 8*m by unfold m; omega)
  have hl : (k:ℝ)^2 ≤ 64*(m:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2]
  have ha : B/(m:ℝ)^2 ≤ (64*B)/(k:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl hB]
  rw [mul_div_assoc] at ha
  change B/(m:ℝ)^2+1 ≤ _
  linarith only [ha]

theorem quotient_from_moment (h : Cover Q C) (hC : 1 ≤ C) (ht : ∀ x : X, Q • x = 0)
    (μ : Cut.Law X) (hk : 8 ≤ k) (hb : 0 ≤ B) (hm : exp (-B) ≤ Dual.moment μ (2^k)) :
    ∃ (H : AddSubgroup X) (z : X),
      log (Nat.card H) ≤ 1000000*C*(B+1) ∧
      exp (-(6400000000*C^2*(B/(k:ℝ)^2+1))) ≤ probability μ (fun x => x-z ∈ H) := by
  let m := (k-1)/4
  have hm' : 1 ≤ m := by unfold m; omega
  have hu : 2^(4*m) ≤ (2:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide)
    (show 4*m ≤ k-1 by unfold m; omega)
  obtain ⟨x,hx⟩ := Dual.moment_to_atom μ (2^(k-1))
  rw [← pow_succ,show k-1+1 = k by omega] at hx
  obtain ⟨Y,_,_,φ,a,hφ,ha⟩ := quotient h hC ht μ hm' hb hu (hm.trans hx)
  obtain ⟨z,hz⟩ := coset_from_push μ φ a ((exp_pos _).trans_le ha)
  refine ⟨φ.ker,z,(log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mpr hφ,?_⟩
  rw [← hz]
  apply le_trans _ ha
  rw [exp_le_exp]
  have hh : B/(m:ℝ)^2 + 1 ≤ 64*(B/(k:ℝ)^2+1) := dyadic_loss hb hk
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg C)]

/-- In the manuscript's notation the hypothesis is J_(2^k)(V) ≥ exp(-B). -/
theorem exact_quotient (h : Cover Q (torsionCost Q)) (ht : ∀ x : X, Q • x = 0)
    (μ : Cut.Law X) (hk : 8 ≤ k) (hb : 0 ≤ B) (hm : exp (-B) ≤ Dual.moment μ (2^k)) :
    ∃ (H : AddSubgroup X) (z : X),
      log (Nat.card H) ≤ 1000000*torsionCost Q*(B+1) ∧
      exp (-(6400000000*(torsionCost Q)^2*(B/(k:ℝ)^2+1))) ≤
        probability μ (fun x => x-z ∈ H) :=
  quotient_from_moment h (torsionCost_one _) ht μ hk hb hm

end
end Erdos82.Rows

end RowExactQuotientPart

section FourierPFRPart

/-! # The rectangle and quotient bounds without a covering hypothesis -/

namespace Erdos82.Rows
open Finset Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [AddCommGroup X] {Q k : ℕ} {c d B : ℝ}

namespace Dual

theorem duality_lemma (hq : 3 ≤ Q)
    (ht : ∀ x : X, Q • x = 0) (μ : Cut.Law X) (ν : Cut.Law (AddChar X ℂ))
    (hc : 0 < c) (hb : c ≤ ‖∑ x, (μ.wt x:ℂ) * ∑ ψ, (ν.wt ψ:ℂ) * ψ x‖)
    (hx : d = log (Nat.card X)) (hd : 16*biasCost c ≤ log d) :
    let K := rectangleConstant (torsionCost Q) Q
    ∃ (B : Finset X) (D : Finset (AddChar X ℂ)) (z : ℂ),
      exp (-K*(d/log d)) ≤ ∑ x ∈ B, μ.wt x ∧
      exp (-K*(d/log d)) ≤ ∑ ψ ∈ D, ν.wt ψ ∧
      ∀ x ∈ B, ∀ ψ ∈ D, ψ x = z :=
  exact_duality (torsion_cover (by omega : 2 ≤ Q)) hq ht μ ν hc hb hx hd

end Dual

theorem quotient_lemma (hq : 2 ≤ Q) (ht : ∀ x : X, Q • x = 0)
    (μ : Cut.Law X) (hk : 8 ≤ k) (hb : 0 ≤ B) (hm : exp (-B) ≤ Dual.moment μ (2^k)) :
    ∃ (H : AddSubgroup X) (z : X),
      log (Nat.card H) ≤ 1000000*torsionCost Q*(B+1) ∧
      exp (-(6400000000*(torsionCost Q)^2*(B/(k:ℝ)^2+1))) ≤
        probability μ (fun x => x-z ∈ H) :=
  exact_quotient (torsion_cover hq) ht μ hk hb hm

end
end Erdos82.Rows

end FourierPFRPart

section RowExactSpreadPart

/-!
# Section 7. A simultaneous bound for all large sets of columns

The sample size absorbs the ordered pivot lists. Keeping the remaining
exponent gives a failure bound exponential in the number of sampled rows
times the logarithm of the number of vertices.
-/

namespace Erdos82.Rows
open Finset Real
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X] [AddCommGroup X]
  {G : SimpleGraph V} {U : Finset V} {Q k d r n : ℕ} {D ε σ δ A T t : ℝ}

theorem spread_cost {x : ℝ} (hn : 0 < (n:ℝ)) (hx : 0 ≤ x) (h : x ≤ exp (-δ*log n))
    (hr : ((1+k+Q*k:ℕ):ℝ) + d + 2 ≤ σ*r) :
    (n:ℝ)^(1+k+Q*k)*(x^r*(n:ℝ)^d) ≤ exp (-(δ-σ)*r*log n) := by
  have he (j : ℕ) : (n:ℝ)^j = exp (j*log n) := by rw [exp_nat_mul,exp_log hn]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hx h r) (by positivity : 0 ≤ (n:ℝ)^d))
    (by positivity : 0 ≤ (n:ℝ)^(1+k+Q*k))).trans
  rw [he,he d,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hr (log_natCast_nonneg n),log_natCast_nonneg n]

theorem spread_from_prediction [NeZero Q] (hd : 0 ≤ D) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 0 < σ) (hs' : σ ≤ δ) (hδ : δ ≤ 1) (hS : 1 ≤ log U.card)
    (h₀ : 1 ≤ δ*log U.card) (hA : coefficient Q D ε σ ≤ A)
    (hr : r = ⌈A*log U.card⌉₊)
    (hp : Prediction G U Q ⌈2*D*log U.card⌉₊ (exp ((1-4*δ)*log U.card)) (1-ε)) :
    ProjectionBound G U Q r (exp (D*log U.card)) (exp ((1-σ)*log U.card))
      (exp (-(δ-σ)*r*log U.card)) := by
  let S := log U.card
  have hS' : 0 < S := one_pos.trans_le hS
  have hn : 0 < (U.card:ℝ) := by
    by_contra! h
    have h' := le_antisymm h (Nat.cast_nonneg _)
    rw [h',log_zero] at hS
    norm_num at hS
  have hr' : ⌈coefficient Q D ε σ*S⌉₊ ≤ r := by
    rw [hr]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hA hS'.le)
  have hr₀ : 0 < r :=
    lt_of_lt_of_le (Nat.ceil_pos.mpr (mul_pos (coefficient_pos Q hd he hs) hS')) hr'
  have ht := one_le_exp (mul_nonneg (sub_nonneg.mpr (hs'.trans hδ)) hS'.le)
  obtain ⟨hk,hq⟩ := pivot_count S D Q
  let d := ⌈3*S/ε⌉₊
  have hq' := sample_ratio he he' hδ hS'.le h₀ (show d = _ from rfl)
  have hx : 0 ≤ exp (-3*δ*S)+(1-ε)^d :=
    add_nonneg (exp_pos _).le (pow_nonneg (sub_nonneg.mpr he') d)
  apply projection_from_prediction (d := d) hp ht hr₀ hk hq (exp_pos _) _
    (exp_pos (-3*δ*S)).le _ (sub_nonneg.mpr he')
  · apply spread_cost hn hx hq'
    exact (sample_exponents hd he hs hS rfl rfl rfl).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr') hs.le)
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hS'.le)
  · rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs' hS'.le]

def columnGroup (v : V → X) (W : Finset V) : AddSubgroup X :=
  AddSubgroup.closure (v '' (W : Set V))

omit [Fintype V] in
theorem Spread.generated_large {v : V → X} (h : Spread U v (exp T) t)
    (W : Finset V) (hw : W ⊆ U) (ht : t ≤ W.card) :
    T < log (Nat.card (columnGroup v W)) := by
  let H := columnGroup v W
  rw [lt_log_iff_exp_lt (Nat.cast_pos.mpr Nat.card_pos)]
  by_contra! hc
  have h' := h (QuotientAddGroup.mk' H) (by rw [QuotientAddGroup.ker_mk']; exact hc) 0
  apply h'.not_ge
  apply ht.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  simp only [mem_filter]
  refine ⟨hw hy,?_⟩
  rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
  exact AddSubgroup.subset_closure ⟨y,hy,rfl⟩

end
end Erdos82.Rows

end RowExactSpreadPart

section RowExactModPart

/-! # Reduction of row predictors and generated row groups to a divisor -/

namespace Erdos82.Rows
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {U : Finset V} {Q q k : ℕ} {ρ x : ℝ}

theorem digit_mod (hd : q ∣ Q) (G : SimpleGraph V) (x y : V) :
    ZMod.castHom hd (ZMod q) (digit G Q x y) = digit G q x y := by
  unfold digit
  split
  · exact map_one _
  · exact map_zero _

theorem shrink_mono {P R : V → V → Prop} (D : Finset V) (x : V)
    (h : ∀ y, P x y → R x y) : shrink P D x ⊆ shrink R D x := by
  intro y hy
  obtain ⟨hy,hp⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,h y hp⟩

theorem Prediction.of_dvd (hd : q ∣ Q) (h : Prediction G U q k ρ x) :
    Prediction G U Q k ρ x := by
  intro f w v B hB hb D hD hd'
  let r := ZMod.castHom hd (ZMod q)
  apply le_trans _ (h (fun i => r (f i)) (fun i j => r (w i j))
    (fun i j => r (v i j)) B hB hb D hD hd')
  apply sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply card_le_card
  apply shrink_mono
  intro j he
  have hc := congrArg r he
  simpa only [r,innerProduct,map_add,map_sum,map_mul,digit_mod] using hc

def matrixRows (H : V → V → ZMod Q) (B D : Finset V) :=
  AddSubgroup.closure (Set.range fun x : ↥B => fun y : ↥D => H x y)

def matrixMod (hd : q ∣ Q) (H : V → V → ZMod Q) (x y : V) :=
  ZMod.castHom hd (ZMod q) (H x y)

def reduceRow (hd : q ∣ Q) (D : Finset V) : (↥D → ZMod Q) →+ (↥D → ZMod q) where
  toFun w y := ZMod.castHom hd (ZMod q) (w y)
  map_zero' := by ext y; exact map_zero _
  map_add' v w := by ext y; exact map_add _ _ _

theorem matrixRows_map (hd : q ∣ Q) (H : V → V → ZMod Q) (B D : Finset V) :
    (matrixRows H B D).map (reduceRow hd D) = matrixRows (matrixMod hd H) B D := by
  rw [matrixRows,AddMonoidHom.map_closure,← Set.range_comp]
  rfl

theorem matrixRows_mod [NeZero Q] (hd : q ∣ Q) (H : V → V → ZMod Q) (B D : Finset V) :
    Nat.card (matrixRows (matrixMod hd H) B D) ≤ Nat.card (matrixRows H B D) := by
  rw [← matrixRows_map]
  let S := (matrixRows H B D : Set (↥D → ZMod Q))
  change Nat.card (↥(reduceRow hd D '' S)) ≤ Nat.card (↥S)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  exact Set.ncard_image_le

end
end Erdos82.Rows

end RowExactModPart

section RowExactProjectionPart

/-!
# Section 7. Projection onto uniformly sampled rows

The prediction obstruction holds at exponent δ₁ = δ/8. We take σ = δ/128.
The exceptional probability is bounded by N^(-(δ₁/4-σ)r), for every
sampling coefficient beyond the displayed threshold.
-/

namespace Erdos82.Rows
open Finset Real Exposure
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {C D A δ l : ℝ} {Q r : ℕ}

def projectStart (Q : ℕ) (C D δ l : ℝ) :=
  Dual.start (reduced Q) (Dual.depth (reduced Q) C D δ) l δ

theorem projection_spread (hcv : Cover Q C) (hC : 1 ≤ C) (hq : 3 ≤ Q)
    (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40)
    (hD : 1 ≤ D) (hA : coefficient Q D (l/8) (δ/128) ≤ A)
    (hn : projectStart Q C D δ l ≤ U.card) (hr : r = ⌈A*log U.card⌉₊) :
    ProjectionBound G U Q r (exp (D*log U.card)) (exp ((1-δ/128)*log U.card))
      (exp (-(δ/8/4-δ/128)*r*log U.card)) := by
  obtain ⟨hq',hdv⟩ := reduced_spec hq
  have hr' := hq'.lower
  let _ : NeZero Q := ⟨by omega⟩
  let _ : NeZero (reduced Q) := ⟨by omega⟩
  obtain ⟨h,hh,h₀,h₁⟩ := Dual.offset hq'
  have hD' := zero_le_one.trans hD
  unfold projectStart at hn
  have hp := Dual.prediction (hcv.of_dvd hdv) hC (by omega) hh h₀ h₁ hm hl hu hd hd' hD' hn
  obtain ⟨_,hS,hw⟩ := Dual.start_bound hd hd' hl hn
  have h₀' : 1 ≤ δ/8/4*log U.card := by
    have h₁' : (3:ℝ) ≤ reduced Q := by exact_mod_cast hr'
    have h₂ : 0 ≤ Dual.smallScale (Dual.depth (reduced Q) C D δ) := by
      unfold Dual.smallScale
      positivity
    linarith only [h₁',h₂,hw,show 0 ≤ 16/l by positivity]
  rw [show δ/8 = 4*(δ/8/4) by ring] at hp
  exact spread_from_prediction hD' (by positivity) (by linarith) (by positivity)
    (by linarith) (by linarith) hS h₀' hA hr (hp.of_dvd hdv)

/-- Every large set of columns simultaneously generates a large additive subgroup. -/
theorem exact_projection (hcv : Cover Q (torsionCost Q)) (hq : 3 ≤ Q)
    (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40)
    (hD : 1 ≤ D) (hA : coefficient Q D (l/8) (δ/128) ≤ A)
    (hn : projectStart Q (torsionCost Q) D δ l ≤ U.card) (hr : r = ⌈A*log U.card⌉₊)
    (B : Finset V) (hb : B ⊆ U) (hbs : exp ((1-δ/128)*log U.card) ≤ B.card)
    (hb' : 0 < B.card) :
    probability (draws hb' r) (fun R =>
      ∃ W ⊆ U, exp ((1-δ/128)*log U.card) ≤ (W.card:ℝ) ∧
        log (Nat.card (columnGroup (column G Q R) W)) ≤ D*log U.card) ≤
      exp (-(δ/8/4-δ/128)*r*log U.card) := by
  let _ : NeZero Q := ⟨by omega⟩
  apply le_trans _ (projection_spread hcv (torsionCost_one _) hq hm hd hd' hl hu hD hA hn hr
    B hb hbs hb')
  apply sum_le_sum
  intro R _
  split
  · next hw =>
      obtain ⟨W,hW,ht,hg⟩ := hw
      split
      · exact le_rfl
      · next h =>
          exfalso
          apply h
          intro hg'
          exact hg.not_gt (Spread.generated_large hg' W hW ht)
  · split
    · exact (draws hb' r).nn R
    · exact le_rfl

end
end Erdos82.Rows

end RowExactProjectionPart

section RowExactModelPart

/-!
# Section 7. Predictors with complexity measured by the generated row group
-/

namespace Erdos82.Rows
open Finset Real Exposure
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {U B D : Finset V}
  {C L δ l : ℝ} {Q q : ℕ}

def matrixModel (H : V → V → ZMod Q) (B D : Finset V) :
    Dual.Model V (matrixRows H B D) Q where
  u x := if hx : x ∈ B then
    ⟨fun y => H x y, AddSubgroup.subset_closure ⟨⟨x,hx⟩,rfl⟩⟩ else 0
  v y := if hy : y ∈ D then
    { toFun w := w.val ⟨y,hy⟩
      map_zero' := rfl
      map_add' _ _ := rfl } else 0
  a _ := 0
  b _ := 0

def disagreements (G : SimpleGraph V) (H : V → V → ZMod Q) (B D : Finset V) : ℝ :=
  ∑ x ∈ B, ∑ y ∈ D, if H x y = digit G Q x y then 0 else 1

theorem matrix_errors (G : SimpleGraph V) (H : V → V → ZMod Q) (B D : Finset V) :
    (matrixModel H B D).mistakes G B D = disagreements G H B D := by
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  simp [Dual.Model.error,Dual.Model.value,matrixModel,hx,hy]

theorem errors_mod (hd : q ∣ Q) (G : SimpleGraph V) (H : V → V → ZMod Q) (B D : Finset V) :
    disagreements G (matrixMod hd H) B D ≤ disagreements G H B D := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases he : H x y = digit G Q x y
  · simp only [matrixMod,he,digit_mod,ite_true,le_refl]
  · simp only [he,ite_false]
    split <;> norm_num

theorem matrixRows_cost [NeZero Q] (hq : 2 ≤ Q) (H : V → V → ZMod Q) (B D : Finset V)
    (hh : log (Nat.card (matrixRows H B D)) ≤ L*log U.card) :
    Nat.card (matrixRows H B D) ≤ Q^⌈2*L*log U.card⌉₊ := by
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)] at hh
  have hl := hh.trans (pivot_count (log U.card) L Q).1
  exact (show Nat.card (matrixRows H B D) ≤ 2^⌈2*L*log U.card⌉₊ by exact_mod_cast hl).trans
    (Nat.pow_le_pow_left hq _)

theorem penalty_mono {Q n K N g g' : ℕ} (hC : 1 ≤ C) (hg : 0 < g) (hh : g ≤ g') :
    Dual.penalty C Q n K N g ≤ Dual.penalty C Q n K N g' := by
  have hc := one_pos.trans_le hC
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hg) (Nat.cast_le.mpr hh))
    (by unfold Dual.slope; positivity)

end
end Erdos82.Rows

end RowExactModelPart

section RowExactPredictPart

/-!
# Section 7. A lower bound for the fraction of mispredicted entries

The hypothesis uses the group generated by the rows restricted to the
specified rectangle. Neither side of the rectangle must be disjoint
from the other, and no factorization of the matrix is assumed.
-/

namespace Erdos82.Rows
open Finset Real Exposure
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U B D : Finset V}
  {C L δ l : ℝ} {Q : ℕ}

set_option maxHeartbeats 600000 in
theorem matrix_obstruction [NeZero Q] (hcv : Cover Q C) (hC : 1 ≤ C)
    (hq : Dual.Admissible Q) (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40) (hL : 0 ≤ L)
    (hn : Dual.start Q (Dual.depth Q C L δ) l δ ≤ U.card)
    (hB : B ⊆ U) (hb : exp ((1-δ/8)*log U.card) ≤ B.card)
    (hD : D ⊆ U) (he : exp ((1-δ/8)*log U.card) ≤ D.card)
    (H : V → V → ZMod Q) (hh : log (Nat.card (matrixRows H B D)) ≤ L*log U.card) :
    l/8*((B.card:ℝ)*D.card) ≤ disagreements G H B D := by
  let n := Dual.depth Q C L δ
  have hr := hq.lower
  obtain ⟨h,hh',h₀,h₁⟩ := Dual.offset hq
  have hn' : 1 ≤ n := by unfold n Dual.depth; omega
  have ht (x : matrixRows H B D) : Q • x = 0 := by
    apply Subtype.ext
    change Q • x.val = 0
    funext j
    simp [nsmul_eq_mul]
  have hi := Dual.induction_bound hcv hC hh' h₀ h₁ (by omega) hn' hm hl hu
    (cutoff_pos _ _) _ ht (matrixModel H B D) B hB D hD rfl
  have hk := matrixRows_cost (by omega) H B D hh
  have hw := (penalty_mono hC Nat.card_pos hk).trans
    (Dual.penalty_exponential hC (by omega : 1 ≤ Q) hL hd hd' hl (le_refl n) hn)
  have hp := Dual.penalty_on_rectangle hl (exp_pos _).le hw hb he
  unfold Dual.Bound Dual.area at hi
  rw [matrix_errors] at hi
  linarith only [hi,hp]

/-- The prediction lemma for arbitrary matrices over any residue ring of order ≥ 3. -/
theorem exact_predict (hcv : Cover Q (torsionCost Q)) (hq : 3 ≤ Q)
    (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40) (hL : 0 < L)
    (hn : projectStart Q (torsionCost Q) L δ l ≤ U.card)
    (hB : B ⊆ U) (hb : exp ((1-δ/8)*log U.card) ≤ B.card)
    (hD : D ⊆ U) (he : exp ((1-δ/8)*log U.card) ≤ D.card)
    (H : V → V → ZMod Q) (hh : log (Nat.card (matrixRows H B D)) ≤ L*log U.card) :
    l/8*((B.card:ℝ)*D.card) ≤
      ∑ x ∈ B, ∑ y ∈ D, if H x y = digit G Q x y then 0 else 1 := by
  obtain ⟨hq',hdv⟩ := reduced_spec hq
  have hr := hq'.lower
  let _ : NeZero Q := ⟨by omega⟩
  let _ : NeZero (reduced Q) := ⟨by omega⟩
  apply le_trans _ (errors_mod hdv G H B D)
  apply matrix_obstruction (hcv.of_dvd hdv) (torsionCost_one _) hq' hm hd hd' hl hu hL.le
    hn hB hb hD he
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (matrixRows_mod hdv H B D))).trans hh

end
end Erdos82.Rows

end RowExactPredictPart

section PredictionPFRPart

/-! # Mispredicted entries and exceptional projections -/

namespace Erdos82.Rows
open Finset Real Exposure
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V}
  {L A δ l : ℝ} {Q r : ℕ}

theorem predict_lemma {B D : Finset V} (hq : 3 ≤ Q)
    (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40) (hL : 0 < L)
    (hn : projectStart Q (torsionCost Q) L δ l ≤ U.card)
    (hB : B ⊆ U) (hb : exp ((1-δ/8)*log U.card) ≤ B.card)
    (hD : D ⊆ U) (he : exp ((1-δ/8)*log U.card) ≤ D.card)
    (H : V → V → ZMod Q) (hh : log (Nat.card (matrixRows H B D)) ≤ L*log U.card) :
    l/8*((B.card:ℝ)*D.card) ≤
      ∑ x ∈ B, ∑ y ∈ D, if H x y = digit G Q x y then 0 else 1 :=
  exact_predict (torsion_cover (by omega : 2 ≤ Q)) hq hm hd hd' hl hu hL hn hB hb hD he H hh

theorem projection_lemma {D : ℝ} (hq : 3 ≤ Q)
    (hm : Mixed G U (cutoff U.card δ) (4*l))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 < l) (hu : l ≤ 1/40)
    (hD : 1 ≤ D) (hA : coefficient Q D (l/8) (δ/128) ≤ A)
    (hn : projectStart Q (torsionCost Q) D δ l ≤ U.card) (hr : r = ⌈A*log U.card⌉₊)
    (B : Finset V) (hb : B ⊆ U) (hbs : exp ((1-δ/128)*log U.card) ≤ B.card)
    (hb' : 0 < B.card) :
    probability (draws hb' r) (fun R =>
      ∃ W ⊆ U, exp ((1-δ/128)*log U.card) ≤ (W.card:ℝ) ∧
        log (Nat.card (columnGroup (column G Q R) W)) ≤ D*log U.card) ≤
      exp (-(δ/8/4-δ/128)*r*log U.card) :=
  exact_projection (torsion_cover (by omega : 2 ≤ Q)) hq hm hd hd' hl hu hD hA hn hr B hb hbs hb'

end
end Erdos82.Rows

end PredictionPFRPart

section RowExactFactorPart

/-! # Factorization and prediction by a matrix with few generated rows -/

namespace Erdos82.Rows
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {U B D : Finset V} {Q k : ℕ} [NeZero Q] {ρ x : ℝ}

theorem matrixRows_factor (H : V → V → ZMod Q) (B D : Finset V)
    (hk : Nat.card (matrixRows H B D) ≤ 2^k) :
    ∃ w v : V → Fin k → ZMod Q, ∀ i ∈ B, ∀ j ∈ D, innerProduct (v j) (w i) = H i j := by
  by_cases hb : B.Nonempty
  · let _ : Nonempty ↥B := hb.to_subtype
    let e := Fintype.equivFin ↥D
    let S := (matrixRows H B D : Set (↥D → ZMod Q))
    let r : (↥D → ZMod Q) →+ (Fin (Fintype.card ↥D) → ZMod Q) :=
      { toFun := fun f => f ∘ e.symm
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let a (i : ↥B) := r (fun j => H i j)
    have hcard : Nat.card ((matrixRows H B D).map r) ≤ 2^k := by
      apply le_trans _ hk
      change Nat.card (↥(r '' S)) ≤ Nat.card (↥S)
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
      exact Set.ncard_image_le
    have hm (i : ↥B) : a i ∈ (matrixRows H B D).map r :=
      ⟨_,AddSubgroup.subset_closure ⟨i,rfl⟩,rfl⟩
    obtain ⟨f,hf⟩ := pivots a _ hm hcard
    choose c hc using hf
    let w (i : V) := if h : i ∈ B then c ⟨i,h⟩ else 0
    let v (j : V) (t : Fin k) := H (f t) j
    refine ⟨w,v,?_⟩
    intro i hi j hj
    have hp := congrFun (hc ⟨i,hi⟩) (e ⟨j,hj⟩)
    simp only [linComb,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a,r,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,Function.comp_apply,Equiv.symm_apply_apply] at hp
    rw [innerProduct,← hp]
    exact sum_congr rfl fun t _ => by simp [v,w,hi,mul_comm]
  · exact ⟨0,0,fun _ hi => (hb ⟨_,hi⟩).elim⟩

theorem Prediction.matrix (h : Prediction G U Q k ρ x)
    (H : V → V → ZMod Q) (f : V → ZMod Q)
    (hB : B ⊆ U) (hb : ρ ≤ B.card) (hD : D ⊆ U) (hd : ρ ≤ D.card)
    (hk : Nat.card (matrixRows H B D) ≤ 2^k) :
    (∑ i ∈ B, ((shrink (fun i j => f i + H i j = digit G Q i j) D i).card:ℝ))
      ≤ B.card * (x * D.card) := by
  obtain ⟨w,v,hw⟩ := matrixRows_factor H B D hk
  apply le_trans _ (h f w v B hB hb D hD hd)
  apply sum_le_sum
  intro i hi
  apply Nat.cast_le.mpr
  apply card_le_card
  have hh (P R : V → V → Prop) (hpr : ∀ j ∈ D, P i j → R i j) : shrink P D i ⊆ shrink R D i := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,hpr j hj hp⟩
  apply hh
  intro j hj hp
  rwa [hw i hi j hj]

end
end Erdos82.Rows

end RowExactFactorPart

section ConvexPart

/-! # The matrix box as an actual subset of the convex hull -/

namespace Erdos82.Batch
open Finset
open scoped Classical
noncomputable section

variable {R C : Type} [Fintype R] [Fintype C] {τ : ℝ}

def entryMatrix (i : R) (j : C) : R → C → ℝ :=
  fun k l => if i = k then (if j = l then 1 else 0) else 0

theorem entry_expansion (M : R → C → ℝ) :
    (∑ i, ∑ j, M i j • entryMatrix i j) = M := by
  ext k l
  simp [Finset.sum_apply,entryMatrix,mul_ite,sum_ite_irrel]

theorem matrix_dual (f : StrongDual ℝ (R → C → ℝ)) (M : R → C → ℝ) :
    (∑ i, ∑ j, f (entryMatrix i j) * M i j) = f M := by
  have hh := congrArg f (entry_expansion M)
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using hh

/-- A compact convex hull and the response inequality exclude strict separation. -/
theorem Rich.mem_convexHull {valid : (R → C → ℝ) → Prop} (h : Rich τ valid)
    (hf : {M | valid M}.Finite)
    (x : R → C → ℝ) (hx : ∀ i j, τ ≤ x i j ∧ x i j ≤ 1-τ) :
    x ∈ convexHull ℝ {M | valid M} := by
  by_contra hn
  obtain ⟨f,u,hu,hs⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (hf.isClosed_convexHull ℝ) hn
  obtain ⟨M,hm,_,hd⟩ := h.respond x hx (fun i j => f (entryMatrix i j))
  simp only [mul_sub,sum_sub_distrib,matrix_dual] at hd
  exact (not_lt.mpr (sub_nonpos.mp hd))
    (hu.trans (hs M (subset_convexHull ℝ {M | valid M} hm)))

theorem Rich.box_subset_convexHull {valid : (R → C → ℝ) → Prop} (h : Rich τ valid)
    (hf : {M | valid M}.Finite) :
    {x : R → C → ℝ | ∀ i j, τ ≤ x i j ∧ x i j ≤ 1-τ} ⊆ convexHull ℝ {M | valid M} :=
  fun x hx => h.mem_convexHull hf x hx

end
end Erdos82.Batch

end ConvexPart

section ConvexHullsPart

/-! # The row and matrix cubes of Section 7.4 -/

namespace Erdos82.Rows.Hulls
open Batch Exposure Finset Groups
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {a b : ℕ} {σ τ κ : ℝ} {U : Finset V}
    (G : SimpleGraph V) (μ : Cut.Law (Fin b → V)) (x : Fin a → V)

/-- A valid matrix is among the finitely many zero-one matrices. -/
theorem valid_finite (σ : ℝ) : {M | valid G x μ σ M}.Finite := by
  refine (Set.finite_range (fun w : Fin a → Fin b → Bool => fun i => score (w i))).subset ?_
  intro M hm
  obtain ⟨w,hw,_⟩ := hm
  exact ⟨w,funext fun i => funext fun j => (hw i j).symm⟩

theorem matrix_box (hu : ∀ i, x i ∈ U) (ht : 0 ≤ τ) (hs : (2:ℝ)^b * κ ≤ 1)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hc : σ ≤ κ^a)
    (hb : ∀ p : Equiv.Perm (Fin a), Budget (fun i => (p i).val) τ
      (Hit (danger G μ p U σ κ τ) x)) :
    {z : Fin a → Fin b → ℝ | ∀ i j, 2*τ ≤ z i j ∧ z i j ≤ 1-2*τ} ⊆
      convexHull ℝ {M | valid G x μ σ M} :=
  (matrix_rich G μ x hu ht hs hk hk' hc hb).box_subset_convexHull (valid_finite G μ x σ)

/-- The adjacency matrix with entries in the real numbers. -/
def matrixOf (Y : Fin b → V) : Fin a → Fin b → ℝ := fun i => score (word G (x i) Y)

omit [Fintype V] in
theorem matrixOf_eq (w : Fin a → Fin b → Bool) (Y : Fin b → V)
    (h : ∀ i j, G.Adj (x i) (Y j) ↔ w i j = true) :
    matrixOf G x Y = fun i => score (w i) := by
  have he (i) : word G (x i) Y = w i := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [word,h i j]
  exact funext fun i => congrArg score (he i)

theorem matrix_event (M : Fin a → Fin b → ℝ) (hm : valid G x μ σ M) :
    σ ≤ probability μ (fun Y => matrixOf G x Y = M) := by
  obtain ⟨w,hw,hμ⟩ := hm
  apply hμ.trans (prob_mono μ ?_)
  intro Y hY
  exact (matrixOf_eq G x w Y hY).trans (funext fun i => funext fun j => (hw i j).symm)

def rowSet (v : V) (σ : ℝ) : Set (Fin b → ℝ) :=
  {z | σ ≤ probability μ (fun Y => score (word G v Y) = z)}

theorem row_box (v : V) (hv : Prepared G μ σ τ v) :
    {z : Fin b → ℝ | ∀ j, τ ≤ z j ∧ z j ≤ 1-τ} ⊆ convexHull ℝ (rowSet G μ v σ) := by
  let X : Fin 1 → V := fun _ => v
  let f : (Fin 1 → Fin b → ℝ) →ₗ[ℝ] (Fin b → ℝ) := LinearMap.proj 0
  have hs : f '' {M | valid G X μ σ M} ⊆ rowSet G μ v σ := by
    rintro _ ⟨M,hm,rfl⟩
    exact (matrix_event G μ X M hm).trans (prob_mono μ fun _ he => congrFun he 0)
  intro z hz
  have hx := (singleton G v μ hv).mem_convexHull (valid_finite G μ X σ)
    (fun _ => z) (fun _ => hz)
  apply (convexHull_mono hs)
  rw [← f.image_convexHull]
  exact ⟨_,hx,rfl⟩

end
end Erdos82.Rows.Hulls

end ConvexHullsPart

section ConvexRiskPart

/-! # Finite exception estimates for the actual convex hull inclusions -/

namespace Erdos82.Rows.Hulls
open Batch Exposure Finset Groups
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {a b : ℕ} {σ τ κ ξ η δ l : ℝ} {U : Finset V}
    (G : SimpleGraph V) (μ : Cut.Law (Fin b → V))

def RowCube (σ τ : ℝ) (v : V) : Prop :=
  {z : Fin b → ℝ | ∀ j, τ ≤ z j ∧ z j ≤ 1-τ} ⊆ convexHull ℝ (rowSet G μ v σ)

def matrixSet (x : Fin a → V) (σ : ℝ) : Set (Fin a → Fin b → ℝ) :=
  {M | σ ≤ probability μ (fun Y => matrixOf G x Y = M)}

def MatrixCube (σ τ : ℝ) (x : Fin a → V) : Prop :=
  {z : Fin a → Fin b → ℝ | ∀ i j, τ ≤ z i j ∧ z i j ≤ 1-τ} ⊆
    convexHull ℝ (matrixSet G μ x σ)

theorem row_hull_exceptions (h : Groups.Spread μ U.card ξ) (hu : On U μ.wt)
    (hs : 0 ≤ σ) (c : Setting G U b δ l τ ξ σ) :
    ((U.filter fun v => ¬RowCube G μ σ τ v).card:ℝ) ≤ allCost U.card b δ l := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (row_exceptions G μ h hu hs c)
  intro v hv
  obtain ⟨hu',hn⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hu',fun hp => hn (row_box G μ v hp)⟩

theorem cube_of_rich {x : Fin a → V} (hr : Rich τ (valid G x μ σ)) :
    MatrixCube G μ σ τ x := by
  apply (hr.box_subset_convexHull (valid_finite G μ x σ)).trans
  exact convexHull_mono (fun M hm => matrix_event G μ x M hm)

theorem matrix_hull_failure (ν : Cut.Law (Fin a → V))
    (h : Groups.Spread μ U.card ξ) (hu : On U μ.wt)
    (h' : Groups.Spread ν U.card ξ) (hu' : On U ν.wt)
    (c : MatrixSetting G U a b δ l τ ξ η κ σ) :
    probability ν (fun x => ¬MatrixCube G μ σ (2*τ) x) ≤ risk U.card a δ := by
  apply le_trans _ (matrix_failure G μ ν h hu h' hu' c)
  exact prob_mono ν fun _ hn hr => hn (cube_of_rich G μ hr)

end
end Erdos82.Rows.Hulls

end ConvexRiskPart

section ConvexSettingPart

/-! # The finite parameter choices for the two hull estimates -/

namespace Erdos82.Rows.Hulls
open Batch Exposure Finset Groups Real
open scoped Classical
noncomputable section

/-- The two probability cutoffs from Section 7.4. -/
def criticalMass (B : ℕ) (l : ℝ) := l^B/(2:ℝ)^(B+1)
def criticalProduct (B : ℕ) (l : ℝ) := (min (criticalMass B l) ((2:ℝ)^B)⁻¹)^B

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {a b B : ℕ} {l τ δ ζ c : ℝ}

theorem criticalMass_twice (B : ℕ) (l : ℝ) : criticalMass B l = 2*rowMass B l := by
  rw [criticalMass,rowMass,pow_succ]
  ring

theorem criticalMass_gt (B : ℕ) (hl : 0 < l) : rowMass B l < criticalMass B l := by
  rw [criticalMass_twice]
  linarith only [rowMass_pos B hl]

theorem criticalMass_le (hl : 0 < l) (hl' : l ≤ 1) (hb : b ≤ B) :
    (2:ℝ)^b * criticalMass B l ≤ l^b * (1/2) := by
  have he : (2:ℝ)^B * criticalMass B l = l^B * (1/2) := by
    rw [criticalMass,pow_succ]
    field_simp
  have hp := (rowMass_pos B hl).trans (criticalMass_gt B hl)
  exact (mul_le_mul_of_nonneg_right (power_le hb) hp.le).trans (he.le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl.le hl' hb) (by norm_num)))

theorem criticalProduct_eq (B : ℕ) (hl : 0 < l) (hl' : l ≤ 1) :
    criticalProduct B l = (criticalMass B l)^B := by
  have hh := criticalMass_le hl hl' (le_refl B)
  have he : criticalMass B l ≤ ((2:ℝ)^B)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    linarith only [hh,pow_le_one₀ hl.le hl' (n := B)]
  exact congrArg (fun x : ℝ => x^B) (min_eq_left he)

omit [Fintype V] in
theorem critical_setting (hb : b ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 < τ) (hz : ζ ≤ δ*τ/10000) (hl : 0 < l) (hl' : l ≤ 1)
    (hG : NeighbourControl G U δ l) (hn : minimumLog B l δ ζ ≤ log U.card)
    (hc : c < criticalMass B l) :
    Setting G U b δ l (τ/4) (4*ζ) c := by
  have hh := (minimumLog_spec B l δ ζ).2.1.trans hn
  have hp := lt_of_lt_of_le (by positivity : 0 < 64/δ) hh
  have hu : 8 ≤ δ*log U.card := by linarith only [(div_le_iff₀ hd).mp hh]
  exact ⟨hG,hp,hd,hl,hl',by positivity,
    by linarith only [hz,mul_pos hd ht],cutoff_strict hd' hu,trials_le hb hl hd hn,
    (mul_lt_mul_of_pos_left hc (by positivity : 0 < (2:ℝ)^b)).trans_le
      (criticalMass_le hl hl' hb)⟩

omit [Fintype V] in
theorem critical_matrix_setting (ha : a ≤ B) (hb : b ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 < τ) (hz₀ : 0 < ζ) (hz : ζ ≤ δ*τ/10000) (hl : 0 < l) (hl' : l ≤ 1)
    (hG : NeighbourControl G U δ l) (hn : minimumLog B l δ ζ ≤ log U.card)
    (hc : rowMass B l < c) (hc' : c < criticalMass B l) :
    MatrixSetting G U a b δ l (τ/4) (2*ζ) (4*ζ) c (c^B) := by
  have hp := (rowMass_pos B hl).trans hc
  have hw := critical_setting hb hd hd' ht hz hl hl' hG hn hc'
  have hg : (2:ℝ)^b*c ≤ 1 := by linarith only [hw.mass,pow_le_one₀ hl.le hl' (n := b)]
  have he : c ≤ 1 := (le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))).trans hg
  exact ⟨hw,by linarith only [hz₀],
    (matrixMass_shift hl hz₀ hn).trans (pow_le_pow_left₀ (rowMass_pos B hl).le hc.le B),
    hp,he,hg,pow_le_pow_of_le_one hp.le he ha,by linarith only [hz,mul_pos hd ht],
    defect_le ha hb hl hl' hd hd' hn⟩

end
end Erdos82.Rows.Hulls

end ConvexSettingPart

section ConvexGapPart

/-! # Preserving weak mass inequalities at the endpoint of a finite spectrum -/

namespace Erdos82.Rows.Hulls
open Batch Exposure Finset Groups Filter
open scoped Classical Topology
noncomputable section

/-- Decreasing the threshold slightly leaves all tests on a finite list unchanged. -/
theorem finite_gap {I : Type} [Fintype I] (w : I → ℝ) (N : ℕ)
    {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ, a < c ∧ c < b ∧ ∀ i, c^N ≤ w i → b^N ≤ w i := by
  have he : ∀ᶠ c : ℝ in 𝓝[<] b, ∀ i, c^N ≤ w i → b^N ≤ w i := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : b^N ≤ w i
    · exact Eventually.of_forall fun _ _ => h
    have hc : ContinuousAt (fun c : ℝ => c^N) b := continuousAt_id.pow N
    have ht : ∀ᶠ c : ℝ in 𝓝 b, w i < c^N :=
      hc.eventually (lt_mem_nhds (not_le.mp h))
    exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ hc hle => (hc.not_ge hle).elim
  have ha : ∀ᶠ c : ℝ in 𝓝[<] b, a < c :=
    (lt_mem_nhds hab : ∀ᶠ c in 𝓝 b, a < c).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ c : ℝ in 𝓝[<] b, c < b := self_mem_nhdsWithin
  exact (ha.and (hb.and he)).exists

variable {V : Type} [Fintype V] {a b : ℕ} {σ σ' τ : ℝ}
    (G : SimpleGraph V) (μ : Cut.Law (Fin b → V))

def Stable (a : ℕ) (σ' σ : ℝ) : Prop :=
  ∀ (x : Fin a → V) (w : Fin a → Fin b → Bool),
    σ' ≤ probability μ (fun Y => matrixOf G x Y = fun i => score (w i)) →
    σ ≤ probability μ (fun Y => matrixOf G x Y = fun i => score (w i))

theorem stable_threshold (a N : ℕ) {l r : ℝ} (hl : l < r) :
    ∃ c : ℝ, l < c ∧ c < r ∧ Stable G μ a (c^N) (r^N) := by
  let f (z : (Fin a → V) × (Fin a → Fin b → Bool)) :=
    probability μ (fun Y => matrixOf G z.1 Y = fun i => score (z.2 i))
  obtain ⟨c,hc,hc',h⟩ := finite_gap f N hl
  exact ⟨c,hc,hc',fun x w => h (x,w)⟩

theorem Stable.mass (h : Stable G μ a σ' σ) (x : Fin a → V) (M : Fin a → Fin b → ℝ)
    (hm : valid G x μ σ' M) :
    σ ≤ probability μ (fun Y => matrixOf G x Y = M) := by
  have he := matrix_event G μ x M hm
  obtain ⟨w,hw,_⟩ := hm
  have hM : M = fun i => score (w i) := funext fun i => funext (hw i)
  rw [hM] at he ⊢
  exact h x w he

end
end Erdos82.Rows.Hulls

end ConvexGapPart

section ConvexFinalPart

/-! # Section 7.4 with the weak thresholds and finite exception bounds -/

namespace Erdos82.Rows.Hulls
open Batch Exposure Finset Groups Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {a b B n : ℕ} {l τ δ ζ c σ : ℝ} {μ : Cut.Law (Fin b → V)}

theorem Stable.row_cube (h : Stable G μ 1 c σ) (v : V) (hv : Prepared G μ c τ v) :
    RowCube G μ σ τ v := by
  let X : Fin 1 → V := fun _ => v
  let f : (Fin 1 → Fin b → ℝ) →ₗ[ℝ] (Fin b → ℝ) := LinearMap.proj 0
  have hs : f '' {M | valid G X μ c M} ⊆ rowSet G μ v σ := by
    rintro _ ⟨M,hm,rfl⟩
    exact (Stable.mass G μ h X M hm).trans (prob_mono μ fun _ he => congrFun he 0)
  intro z hz
  have hx := (singleton G v μ hv).mem_convexHull (valid_finite G μ X c)
    (fun _ => z) (fun _ => hz)
  apply (convexHull_mono hs)
  rw [← f.image_convexHull]
  exact ⟨_,hx,rfl⟩

theorem Stable.matrix_cube (h : Stable G μ a c σ) (x : Fin a → V)
    (ht : 0 ≤ τ) (hr : Rich (2*(τ/4)) (valid G x μ c)) :
    MatrixCube G μ σ τ x := by
  intro z hz
  apply convexHull_mono (s := {M | valid G x μ c M})
    (t := matrixSet G μ x σ) (fun M hm => Stable.mass G μ h x M hm)
  apply hr.mem_convexHull (valid_finite G μ x c)
  intro i j
  constructor <;> linarith only [hz i j,ht]

theorem risk_bound (ha : a ≤ B) :
    risk n a δ ≤ permCost B * 2^B * 2^B * exp (-(δ/8)*log n) := by
  have hp : 0 ≤ permCost B := by unfold permCost; positivity
  unfold risk retain
  rw [show δ/4/2 = δ/8 by ring,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (perm_le ha) (power_le ha) (by positivity) hp)
      (power_le ha) (by positivity) (by positivity)) (exp_pos _).le

/-- All but at most N^(1-δ/4) vertices have the full row cube. -/
theorem row_cube_bound (hb : b ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 < τ) (hz : ζ ≤ δ*τ/10000) (hl : 0 < l) (hl' : l ≤ 1)
    (hG : NeighbourControl G U δ l) (hn : minimumLog B l δ ζ ≤ log U.card)
    (h : Groups.Spread μ U.card (4*ζ)) (hu : On U μ.wt) :
    ((U.filter fun v => ¬RowCube G μ (criticalMass B l) (τ/4) v).card:ℝ) ≤
      exp ((1-δ/4)*log U.card) := by
  obtain ⟨c,hc,hc',he⟩ := stable_threshold G μ 1 1 (criticalMass_gt B hl)
  simp only [pow_one] at he
  have hs := critical_setting hb hd hd' ht hz hl hl' hG hn hc'
  have hw := (rowMass_pos B hl).trans hc
  have hh : allCost U.card b δ l ≤ exp ((1-δ/4)*log U.card) := by
    simpa only [defect,Fintype.card_fun,Fintype.card_fin,pow_zero,Nat.cast_one,one_mul] using
      defect_le (Nat.zero_le B) hb hl hl' hd hd' hn
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    ((row_exceptions G μ h hu hw.le hs).trans hh)
  intro v hv
  obtain ⟨hu',hn'⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hu',fun hp => hn' (he.row_cube v hp)⟩

/-- The probability of failure is bounded by an explicit constant times N^(-δ/8). -/
theorem matrix_cube_bound (ha : a ≤ B) (hb : b ≤ B) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 < τ) (hz₀ : 0 < ζ) (hz : ζ ≤ δ*τ/10000) (hl : 0 < l) (hl' : l ≤ 1)
    (hG : NeighbourControl G U δ l) (hn : minimumLog B l δ ζ ≤ log U.card)
    (ν : Cut.Law (Fin a → V))
    (h : Groups.Spread μ U.card (2*ζ)) (hu : On U μ.wt)
    (h' : Groups.Spread ν U.card (2*ζ)) (hu' : On U ν.wt) :
    probability ν (fun x => ¬MatrixCube G μ (criticalProduct B l) τ x) ≤
      permCost B * 2^B * 2^B * exp (-(δ/8)*log U.card) := by
  obtain ⟨c,hc,hc',he⟩ := stable_threshold G μ a B (criticalMass_gt B hl)
  have hs := critical_matrix_setting ha hb hd hd' ht hz₀ hz hl hl' hG hn hc hc'
  rw [criticalProduct_eq B hl hl']
  apply le_trans _ ((matrix_failure G μ ν h hu h' hu' hs).trans (risk_bound ha))
  exact prob_mono ν fun x hn hr => hn (he.matrix_cube x ht.le hr)

end
end Erdos82.Rows.Hulls

end ConvexFinalPart

section AvoidPart

/-! # Avoiding an additional set of forbidden vertices at each insertion -/

namespace Erdos82.Feedback
open Finset Rows Rows.Groups
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {b n : ℕ} {σ ξ : ℝ} (D : Finset V)
    (μ : Cut.Law (Fin b → V))

def Avoids (Y : Fin b → V) := ∀ j, Y j ∉ D

theorem rejection (h : Groups.Spread μ n ξ) :
    probability μ (fun Y => ¬ Avoids D Y) ≤ D.card * (b * rate n ξ) := by
  let f (i : ↥D) := i.val
  have he (Y : Fin b → V) (hy : ¬ Avoids D Y) : ∃ i j, f i = Y j := by
    unfold Avoids at hy
    push Not at hy
    obtain ⟨j,hj⟩ := hy
    exact ⟨⟨Y j,hj⟩,j,rfl⟩
  simpa only [Fintype.card_coe] using (prob_mono μ he).trans (Hulls.avoid_failure μ f h)

open Real in
omit [Fintype V] in
theorem forbidden_cost {K : ℝ} {B : ℕ} (hD : (D.card:ℝ) ≤ K * log n) (hb : b ≤ B)
    (hx : ξ ≤ 1/4) (hn : 4*(K*B)/(1/4)^2 ≤ log n) :
    D.card * (b * rate n ξ) ≤ retain n ξ := by
  have h := linear_exp (by norm_num : (0:ℝ) < 1/4) hn
  have he : (D.card:ℝ) * b ≤ exp (1/4 * log n) := by
    apply le_trans _ h
    rw [mul_right_comm K]
    exact mul_le_mul hD (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans hD)
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right he (show 0 ≤ rate n ξ from (exp_pos _).le)).trans
  unfold rate retain
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hx (log_natCast_nonneg n),log_natCast_nonneg n]

theorem keep_live (G : SimpleGraph V) (x : I → V) (T : I → Prop)
    {S : Finset I} {M : I → Fin b → ℝ} (h : Live G x T μ σ S M)
    (hp : S.card < Fintype.card I) (hs : 0 < σ) (hs' : σ ≤ 1/2)
    (hd : probability μ (fun Y => ¬ Avoids D Y) ≤ σ^(Fintype.card I)) :
    ∃ U : Finset (Fin b → V), σ^(Fintype.card I) ≤ weight μ U ∧
      (∀ Y ∈ U, Avoids D Y) ∧
      ∀ Y ∈ U, ∀ i ∈ S, T i → ∀ j, M i j = (Assembly.adjacency G (x i) (Y j):ℝ) := by
  obtain ⟨w,⟨_,he⟩,hw⟩ := h
  let U := (accepts G x w).filter (Avoids D)
  refine ⟨U,?_,fun _ hy => (mem_filter.mp hy).2,?_⟩
  · have hh : σ^(Fintype.card I) + σ^(Fintype.card I) ≤ σ^S.card := by
      have hh := pow_le_pow_of_le_one hs.le (by linarith : σ ≤ 1) hp
      rw [pow_succ] at hh
      linarith only [hh,mul_le_mul_of_nonneg_left hs' (pow_pos hs S.card).le]
    have hu : weight μ (accepts G x w) ≤ weight μ U + probability μ (fun Y => ¬ Avoids D Y) := by
      rw [← Groups.prob_mem, ← Groups.prob_mem]
      apply le_trans _ (Groups.prob_or μ (fun Y => Y ∈ U) (fun Y => ¬ Avoids D Y))
      apply Groups.prob_mono
      intro Y hy
      by_cases ha : Avoids D Y
      · exact .inl (mem_filter.mpr ⟨hy,ha⟩)
      · exact .inr ha
    linarith only [hh,hw,hu,hd]
  · intro Y hy i hi ht j
    obtain ⟨r,hr,hm⟩ := he i hi ht
    have hh := (mem_filter.mp (mem_filter.mp hy).1).2 i r hr j
    simp only [hm j,Assembly.adjacency,hh]
    split <;> simp

end
end Erdos82.Feedback

end AvoidPart

section AvoidInsertPart

/-! # The whole feedback process with an arbitrary forbidden set -/

namespace Erdos82.Feedback
open Finset Rows.Groups
open scoped Classical
noncomputable section

variable {H V : Type} [Fintype H] [DecidableEq H] [Fintype V]
    {tail B : ℕ} {b : H → ℕ} (F : ∀ g, Finset (Fin (b g)))
    (d : H ≃ Fin (Fintype.card H))
    (a : ↥(frozen F tail) ≃ Fin (frozen F tail).card)
    (G : SimpleGraph V) (x₀ : Index b tail → V)
    (ν : ∀ g, Cut.Law (Fin (width (F g)) → V))
    {σ τ ε : ℝ}

variable (P : Index b tail → Index b tail → ℝ) (p : Batch.Parameters B τ ε)

variable (Z : Finset V)

def Clear (σ : ℝ) (t : ℕ) :=
  ∃ (x : Index b tail → V) (A : Index b tail → Index b tail → ℝ),
    (∀ i ∈ seen F d tail t, x i ∉ Z) ∧
    Viable F d G x₀ ν σ τ t x ∧ fits (frozen F tail) owner G A (seen F d tail t) x ∧
    Batch.Ready (follows F d a) p
      (pending (frozen F tail) owner A P (seen F d tail t)) (seen F d tail t)

theorem start_clear (hz : ∀ i ∈ frozen F tail, x₀ i ∉ Z) (hx : Set.InjOn x₀ (frozen F tail)) :
    Clear F d a G x₀ ν P p Z σ 0 := by
  refine ⟨x₀,0,by rwa [seen_zero],viable_start F d G x₀ ν hx,?_,?_⟩
  · rw [seen_zero]
    intro i hi j hj h
    exact (h.1.elim (fun h => h hi) (fun h => h hj)).elim
  rw [seen_zero]
  have hh : ∀ i ∈ frozen F tail,
      pending (frozen F tail) owner 0 P (frozen F tail) i = 0 := by
    intro i hi
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (fun h => h.1.elim (fun h => h hi) (fun h => h hj))
  exact (frozen_ready F d a p).congr (fun i hi => (hh _ hi).symm)

variable {F d a G x₀ ν p P Z}

set_option maxHeartbeats 2100000 in
theorem Clear.step (g : H) (h : Clear F d a G x₀ ν P p Z σ (d g).val)
    (ht : FrozenTests F a G x₀ ν σ τ) (hsel : Selection F d G ν tail σ τ)
    (hw : ∀ k, 0 < width (F k) ∧ width (F k) ≤ B) (hs : 0 < σ) (hs' : σ ≤ 1/2)
    (hz : ∀ h, Rows.probability (ν h) (fun Y => ¬ Avoids Z Y) ≤ σ^(Fintype.card (Index b tail)))
    (hsym : ∀ i j, P i j = P j i)
    (hq : ∀ i j, counted (frozen F tail) owner i j → ε ≤ P i j ∧ P i j ≤ 1-ε) :
    Clear F d a G x₀ ν P p Z σ ((d g).val+1) := by
  obtain ⟨x,A,hfree,hx,ha,hr⟩ := h
  let S := seen F d tail (d g).val
  let D := seats F tail g
  let u := seating F tail g
  let T (i : Index b tail) := owner i ≠ .inl g
  have hn : 0 < D.card := by unfold D; rw [seats_card]; exact (hw g).1
  have hb : D.card ≤ B := by unfold D; rw [seats_card]; exact (hw g).2
  have hd : Disjoint S D := seen_disjoint F d g
  have hc : ∀ i ∈ S, ∀ j ∈ D, counted (frozen F tail) owner i j :=
    fun _ hi _ hj => seen_counted F d hi hj
  have hk : ∀ i ∈ D, ∀ j ∈ D, ¬ counted (frozen F tail) owner i j := skip_seats F
  obtain ⟨M,hm,hu,hr'⟩ := hr.insert (.inr ⟨g,rfl,rfl⟩) hn hb hd u
    (fun i j => P i (u j).val) (fun i hi j => hq _ _ (hc i hi _ (u j).property))
    (live_start G x T (ν g) σ) (hx.access ht (fun k => (hw k).1) p.hτ hs (by linarith))
  have hlt : S.card < Fintype.card (Index b tail) := by
    have hh := card_le_univ (S ∪ D)
    rw [card_union_of_disjoint hd] at hh
    omega
  obtain ⟨U,hmass,hz',he⟩ := keep_live Z (ν g) G x T hm hlt hs hs' (hz g)
  obtain ⟨y,hy,hold,hnew⟩ := hx.extend hsel U hmass
  refine ⟨y,splice u A M,?_,hy,?_,?_⟩
  · rw [seen_step]
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [hold i hi]
      exact hfree _ hi
    obtain ⟨k,hk⟩ := u.surjective ⟨i,hi⟩
    have heq : (u k).val = i := congrArg Subtype.val hk
    rw [← heq]
    exact hz' _ hnew k
  · rw [seen_step]
    apply splice_fits u _ _ G A M hd hk ha hu hold
    exact fun i hi j hne => he _ hnew i hi hne j
  rw [seen_step]
  exact hr' _ (fun i hi => pending_old u _ _ A P M hd hc hi)
    (pending_new u _ _ A P M hd hc hk hsym)


variable (F d a G x₀ ν)

def ClearTracks (Z : Finset V) (ε C : ℝ) : Prop :=
  ∀ P : Index b tail → Index b tail → ℝ,
    (∀ i j, P i j = P j i) →
    (∀ i j, counted (frozen F tail) owner i j → ε ≤ P i j ∧ P i j ≤ 1-ε) →
    ∃ (Y : ∀ g, Fin (width (F g)) → V) (M : Index b tail → Index b tail → ℝ),
      (∀ i, gather F x₀ Y i ∉ Z) ∧ (∀ g, 0 < (ν g).wt (Y g)) ∧ Function.Injective (gather F x₀ Y) ∧
      (∀ i j : Index b tail, owner i ≠ owner j → counted (frozen F tail) owner i j →
        M i j = (Assembly.adjacency G (gather F x₀ Y i) (gather F x₀ Y j):ℝ)) ∧
      (∀ i j, counted (frozen F tail) owner i j → 0 ≤ M i j ∧ M i j ≤ 1) ∧
      ∀ i, |discrepancy (frozen F tail) owner M P i| ≤ C

set_option maxHeartbeats 1300000 in
theorem tracks_avoiding (Z : Finset V) (hfree : ∀ i ∈ frozen F tail, x₀ i ∉ Z)
    (hz : ∀ h, Rows.probability (ν h) (fun Y => ¬ Avoids Z Y) ≤ σ^(Fintype.card (Index b tail)))
    (hx : Set.InjOn x₀ (frozen F tail))
    (ht : FrozenTests F a G x₀ ν σ τ) (hsel : Selection F d G ν tail σ τ)
    (hw : ∀ k, 0 < width (F k) ∧ width (F k) ≤ B) (hs : 0 < σ) (hs' : σ ≤ 1/2)
    (hb : 0 < B) (hτ : 0 ≤ τ) (hτε : τ < ε) (he : ε ≤ 1) :
    ClearTracks F G x₀ ν Z ε (Batch.limit B τ ε) := by
  let p := Batch.parameters hb hτ hτε he
  intro P hsym hq
  have hh (t) (ht' : t ≤ Fintype.card H) : Clear F d a G x₀ ν P p Z σ t := by
    induction t with
    | zero => exact start_clear F d a G x₀ ν P p Z hfree hx
    | succ t ih =>
      have h := ih (Nat.le_of_succ_le ht')
      obtain ⟨g,hg⟩ := d.surjective ⟨t,ht'⟩
      have hh' : (d g).val = t := congrArg Fin.val hg
      rw [← hh'] at h ⊢
      exact h.step g ht hsel hw hs hs' hz hsym hq
  obtain ⟨x,A,hfree',hx',ha,hb'⟩ := hh _ le_rfl
  have hi := hx'.injective
  rw [seen_all] at hi ha hb' hfree'
  refine ⟨readTuple F x,A,?_,fun g => hx'.support _ (d g).isLt,?_,?_,?_,?_⟩
  · rw [gather_read F x₀ hx'.fixed]
    exact fun i => hfree' i (mem_univ _)
  · rw [gather_read F x₀ hx'.fixed]
    exact fun i j h => hi (mem_univ i) (mem_univ j) h
  · rw [gather_read F x₀ hx'.fixed]
    exact fun i j hn hc => (ha i (mem_univ _) j (mem_univ _) hc).2 hn
  · exact fun i j hc => (ha i (mem_univ _) j (mem_univ _) hc).1
  exact fun i => hb'.error i (mem_univ _)

end
end Erdos82.Feedback

end AvoidInsertPart

section AvoidFullPart

/-! # Feedback with an additional logarithmic forbidden set -/

namespace Erdos82.Feedback
open Finset Rows Rows.Groups
open scoped Classical
noncomputable section

variable {H V : Type} [Fintype H] [DecidableEq H] [Fintype V]
    {tail B : ℕ} {b : H → ℕ} (F : ∀ g, Finset (Fin (b g)))
    (d : H ≃ Fin (Fintype.card H))
    (a : ↥(frozen F tail) ≃ Fin (frozen F tail).card)
    (G : SimpleGraph V) (x₀ : Index b tail → V)
    (ν : ∀ g, Cut.Law (Fin (width (F g)) → V))
    {σ τ ε : ℝ}


include d in
theorem profile_avoiding (Z : Finset V) {K δ l ξ κ : ℝ} {U : Finset V}
    (hfree : ∀ i ∈ frozen F tail, x₀ i ∉ Z)
    (hinj : Set.InjOn x₀ (frozen F tail))
    (ht : FrozenTests F a G x₀ ν σ (2*τ))
    (hw : ∀ k, 0 < width (F k) ∧ width (F k) ≤ B)
    (hq : Fintype.card H ≤ Fintype.card (Index b tail))
    (c : Hulls.Profile G U (Fintype.card (Index b tail)) B δ l τ ξ κ σ)
    (hu : ∀ g, On U (ν g).wt) (hs : ∀ g, Groups.Spread (ν g) U.card ξ)
    (hi : ∀ g Y, 0 < (ν g).wt Y → Function.Injective Y)
    (hb : 0 < B) (hτ : 0 ≤ τ) (hτε : 2*τ < ε) (he : ε ≤ 1) (hs' : σ ≤ 1/2)
    (hz : (Z.card:ℝ) ≤ K * Real.log U.card) (hn : 4*(K*B)/(1/4)^2 ≤ Real.log U.card)
    (hx : ξ ≤ 1/4) :
    ClearTracks F G x₀ ν Z ε (Batch.limit B (2*τ) ε) :=
  tracks_avoiding F d a G x₀ ν Z hfree
    (fun g => (rejection Z (ν g) (hs g)).trans ((forbidden_cost Z hz (hw g).2 hx hn).trans c.mass))
    hinj ht (Hulls.selection G F d ν (fun g => (hw g).2) hq c hu hs hi)
    hw c.positive hs' hb (by positivity) hτε he

end
end Erdos82.Feedback

end AvoidFullPart

section AvoidResultPart

/-! # Realizing actual degrees while avoiding forbidden vertices -/

namespace Erdos82.Feedback
open Finset Rows.Groups
open scoped Classical
noncomputable section

variable {H V : Type} [Fintype H] [DecidableEq H] [Fintype V]
    {tail B : ℕ} {b : H → ℕ} (G : SimpleGraph V) (x₀ : Index b tail → V)
    (F : ∀ g, Finset (Fin (b g))) (ν : ∀ g, Cut.Law (Fin (width (F g)) → V))
    {ε p C : ℝ} (r : Index b tail → ℤ)

set_option maxHeartbeats 600000 in
theorem choose_clear {W : Finset V} (h : ClearTracks F G x₀ ν W ε C) (hR : Room F tail B ε p)
    (hr : ∀ i, |(r i:ℝ) - p*(Fintype.card (Index b tail)-1:ℝ)| ≤
      ε*Fintype.card (Index b tail)/100) :
    ∃ Y : ∀ g, Fin (width (F g)) → V, (∀ i, gather F x₀ Y i ∉ W) ∧ (∀ g, 0 < (ν g).wt (Y g)) ∧
      Function.Injective (gather F x₀ Y) ∧
      ∀ i, |r i - ∑ j, Assembly.adjacency G (gather F x₀ Y i) (gather F x₀ Y j)| ≤
        ⌈C + 2*B + 3⌉ := by
  let Z := frozen F tail
  let P := proposal G Z x₀ r p
  have ht (i j : Index b tail) (hn : i ≠ j) (hf : i ∉ Z ∨ j ∉ Z) :
      ε ≤ P i j ∧ P i j ≤ 1-ε :=
    target_bound (G.comap x₀) Z (fun i => (r i:ℝ)) p hR.free hR.few hR.small hR.positive
      hR.lo hR.hi hr hn hf
  obtain ⟨Y,M,hW,hy,hi,he,ha,hd⟩ := h P
    (target_symm (G.comap x₀) Z (fun i => (r i:ℝ)) p)
    (fun i j hh => ht i j (counted_ne F hh) hh.1)
  refine ⟨Y,hW,hy,hi,realize_row G Z owner x₀ r p M (gather F x₀ Y)
    (le_trans (by decide : 3 ≤ 4) hR.free) ?_
    (gather_frozen F x₀ Y) he ha
    (fun i j hn hf => ⟨hR.positive.trans (ht i j hn hf).1,
      (ht i j hn hf).2.trans (sub_le_self _ hR.positive)⟩) hd⟩
  intro i
  refine le_trans ?_ (owner_bound hR.short hR.length i)
  exact (congrArg card (filter_congr_decidable univ (fun j : Index b tail => owner j = owner i) _)).le

end
end Erdos82.Feedback

namespace Erdos82.Feedback
open Finset Rows Rows.Groups
open scoped Classical
noncomputable section

variable {H I Ω V M : Type} [Fintype H] [DecidableEq H] [DecidableEq I]
    [Fintype Ω] {tail B : ℕ} {b : H → ℕ}
    (μ : Cut.Law Ω) (v : Ω → V) (mark : Ω → M)
    (G : SimpleGraph V) (X : I → V) (A : Finset I) (L : V → Prop)
    (x : ∀ g, Fin (b g) → Ω) (t : Fin tail → Ω)
    (J : H → Finset I) (F : ∀ g, Finset (Fin (b g)))
    (p : Plans J b) (d : ∀ g, Fin (b g) → Fin (A.card+1)) (Y : ∀ g, Fin (width (F g)) → V)

variable [Fintype V] (ν : ∀ g, Cut.Law (Fin (width (F g)) → V))
    {ε π C τ : ℝ} (y : Index b tail → ℕ) (a : ℕ)

set_option maxHeartbeats 900000 in
theorem feedback_avoiding {W D : Finset V} (e : ↥D ≃ ↥A) (he : ∀ i, X (e i).val = i.val)
    (h : ClearTracks F G (v ∘ joined x t) ν W ε C) (hR : Room F tail B ε π)
    (ht : ∀ i, L (v (t i)) ∧ 0 < μ.wt (t i))
    (hν : ∀ g Y, 0 < (ν g).wt Y →
      Realizes μ v mark G X A L (x g) (J g) (F g) (p g) (d g) Y)
    (hp : τ ≤ ε/200)
    (hL : ∀ z, L z → |(Groups.column G X A z:ℝ) - π*A.card| ≤ ε/200*Fintype.card (Index b tail))
    (hy : ∀ j, |(y j:ℝ) - π*A.card - a - π*(Fintype.card (Index b tail)-1:ℝ)| ≤
      τ*Fintype.card (Index b tail))
    (w : I → ℤ) (hr : ∀ i ∈ A, after v G X x t J F p i = w i) :
    ∃ z : Index b tail → V, (∀ i, z i ∉ W) ∧ Function.Injective z ∧
      (∀ j, ∃ u, 0 < μ.wt u ∧ mark u = mark (joined x t j) ∧ v u = z j) ∧
      (∀ i ∈ A, (∑ j, Assembly.adjacency G (X i) (z j)) = w i) ∧
      ∀ i, |(y i:ℤ) - intoCount G D (z i) - a -
        (∑ j, Assembly.adjacency G (z i) (z j))| ≤ ⌈C + 2*B + 3⌉ := by
  have hn := demand_near μ v mark G X A L x t J F p d ν y a ht hν hp hL hy
  obtain ⟨Y,hW,hY,hi,hd⟩ := choose_clear G _ F ν _ h hR hn
  have hY' := fun g => hν g _ (hY g)
  have hc := final_columns μ v mark G X A L x t J F p d Y hY' ht
  refine ⟨final v x t F Y,hW,hi,fun j => (hc j).2.2,final_rows μ v mark G X A L x t J F p d Y hY' w hr,
    fun j => ?_⟩
  rw [column_eq G X A e he,(hc j).2.1]
  exact hd j

end
end Erdos82.Feedback

end AvoidResultPart

section CleanAvoidPart

/-! # Simultaneous feedback with an extra forbidden set -/

namespace Erdos82.Rows.Hulls
open Finset Real Groups
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I]
open Feedback Batch Condition
variable {Ω M H T : Type} [Fintype Ω] [Fintype M] [DecidableEq I] [Fintype H] [DecidableEq H]
    {B tail s N : ℕ} {l δ τ ξ σ κ D₀ χ ρ r ε : ℝ} {U : Finset V} {b : H → ℕ}
    (μ : Cut.Law Ω) (v : Ω → V) (mark : Ω → M)
    (G : SimpleGraph V) (R : Survey I V T) (X : I → V) (A : Finset I) (L : V → Prop)
    (g : H) (S : Finset (Index b tail)) (z : Index b tail → Ω)

variable (F : ∀ g, Finset (Fin (b g)))


set_option maxHeartbeats 1500000 in
theorem clean_avoiding (W : Finset V) {K : ℝ}
    (hfree : ∀ i ∈ frozen F tail, v (z i) ∉ W)
    (hh : Set.InjOn (v ∘ z) (frozen F tail))
    (hs : ∀ y, 0 < μ.wt y → v y ∈ U) (hu : ∀ j, v (z j) ∈ U)
    (hn : (frozen F tail).card ≤ Fintype.card (Index b tail)/4)
    (hc : Clean μ v mark G R X A L z U D₀ ξ σ (2*τ))
    (hw : ∀ g, 0 < width (F g) ∧ width (F g) ≤ B)
    (hq : Fintype.card H ≤ Fintype.card (Index b tail))
    (c : Profile G U (Fintype.card (Index b tail)) B δ l τ ξ κ σ)
    (hb : 0 < B) (ht : 0 ≤ τ) (he : 2*τ < ε) (he' : ε ≤ 1) (hs' : σ ≤ 1/2)
    (hz : (W.card:ℝ) ≤ K * log U.card) (hlog : 4*(K*B)/(1/4)^2 ≤ log U.card)
    (hx : ξ ≤ 1/4)
    (D : ∀ g, Finset (Fin (b g) → Ω)) (hp : ∀ g, 0 < weight (original μ (Fin (b g))) (D g))
    (hm : ∀ g, (⟨F g,D g⟩ : Entry Ω (b g)) ∈ Groups.candidates μ v mark G R X A L (block z g) U.card D₀ ξ)
    (hy : ∀ g, Groups.Spread (conditional _ (hp g) (free (F g) v)) U.card ξ) :
    ClearTracks F G (v ∘ joined (block z) (rest z))
      (fun g => conditional _ (hp g) (free (F g) v)) W ε (Batch.limit B (2*τ) ε) := by
  let a := Fintype.equivFinOfCardEq (α := ↥(frozen F tail)) (Fintype.card_coe _)
  have hz' : joined (block z) (rest z) = z := by
    funext j
    rcases j with ⟨g,i⟩|j <;> rfl
  have hh' := frozen_tests μ v mark G R X A L z F a hu hn hc
  refine profile_avoiding F (Fintype.equivFin H) a G _ _ W ?_ ?_
    (fun i g hi => hh' i g hi (D g) (hp g) (hm g) (hy g)) hw hq c
    (fun g => free_on μ (F g) v (hp g) hs) hy
    (fun g => candidate_injective μ v mark G X A L R (block z g) (hp g) (hm g))
    hb ht he he' hs' hz hlog hx
  · rw [hz']
    exact hfree
  rwa [hz']

end
end Erdos82.Rows.Hulls

end CleanAvoidPart

section MenusPart

/-! # Simultaneous tests for arbitrary maps from local samples to candidate lists -/

namespace Erdos82.Rows.Hulls.Menus
open Finset Real Groups Feedback Batch Condition
open scoped Classical
noncomputable section

variable {V Ω H : Type} [Fintype V] [Fintype H] [DecidableEq H]
    {B tail s N : ℕ} {l δ τ ξ σ κ χ r ε : ℝ} {U : Finset V} {b : H → ℕ}
    (v : Ω → V) (G : SimpleGraph V)
    (L : ∀ g, (Fin (b g) → Ω) → Finset (TupleLaws V))
    (g : H) (S : Finset (Index b tail)) (z : Index b tail → Ω)

def valid (b : H → ℕ) (g : H) (U : Finset V) (ξ : ℝ) (w : TupleLaws V) :=
  w.1 ≤ b g ∧ Groups.Spread w.2 U.card ξ ∧ On U w.2.wt

def danger (U : Finset V) (ξ σ τ : ℝ) :=
  ((L g (block z g)).filter (valid b g U ξ)).biUnion fun w =>
    barrier G (v ∘ z) S w.2 U σ τ

theorem danger_past (y : Index b tail → Ω)
    (h : ∀ i ∈ revealed g S, z i = y i) :
    danger v G L g S z U ξ σ τ =
    danger v G L g S y U ξ σ τ := by
  have he : block z g = block y g :=
    funext fun j => h _ (mem_union_left _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
  have hh (i) (hi : i ∈ S) : (v ∘ z) i = (v ∘ y) i :=
    congrArg v (h i (mem_union_right _ hi))
  unfold danger
  rw [he]
  simp_rw [barrier_past G (v ∘ z) S _ (v ∘ y) hh]

omit [DecidableEq H] in
theorem danger_cost (hb : b g ≤ B) (hB : 0 < B)
    (hr : ((L g (block z g)).card:ℝ) ≤ exp (χ*log U.card))
    (c : Profile G U (Fintype.card (Index b tail)) B δ l τ ξ κ σ) :
    ((danger v G L g S z U ξ σ (2*τ)).card:ℝ) ≤
      frozenCost U.card (Fintype.card (Index b tail)) B δ χ := by
  let Z := (L g (block z g)).filter (valid b g U ξ)
  have hw (w : TupleLaws V) (hz : w ∈ Z) :
      ((barrier G (v ∘ z) S w.2 U σ (2*τ)).card:ℝ) ≤
        histories (Fintype.card (Index b tail)) B * exp ((1-δ/4)*log U.card) := by
    obtain ⟨hl,hs,hu⟩ := (mem_filter.mp hz).2
    exact barrier_bound G (v ∘ z) S w.2 (hl.trans hb) hB hs hu c
  unfold danger
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum hw).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_filter_le _ _)).trans hr)
    (by unfold histories; positivity)

def Clean (U : Finset V) (ξ σ τ : ℝ) :=
  ∀ (g : H) (S : Finset (Index b tail)) (i : Index b tail),
    owner i ≠ .inl g → i ∉ S → S.card ≤ Fintype.card (Index b tail)/4 →
    v (z i) ∉ danger v G L g S z U ξ σ τ

variable [Fintype Ω] {J C : Type} [AddCommGroup C] [Fintype C]
    (P : Model Ω J C) (ι : Index b tail ≃ Fin s ⊕ Fin s)

set_option maxHeartbeats 900000 in
theorem clean_probability (hs : GoodScale P.collision N s ε)
    (hb : ∀ g, b g ≤ B) (hB : 0 < B) (hlen : 4*(B+1) ≤ s)
    (hq : Fintype.card H ≤ Fintype.card (Index b tail))
    (ha : ∀ y, probability P.law (fun x => v x = y) ≤ r) (hr : 0 ≤ r)
    (hl : ∀ g t, ((L g t).card:ℝ) ≤ exp (χ*log U.card))
    (c : Profile G U (Fintype.card (Index b tail)) B δ l τ ξ κ σ) :
    probability (P.conditioned hs.2.1) (fun y =>
      ¬ Clean v G L (paired ι y) U ξ σ (2*τ)) ≤
      totalCost U.card (Fintype.card (Index b tail)) B N δ χ r ε := by
  let q := Fintype.card (Index b tail)
  let K := exp (ε*N) * (frozenCost U.card q B δ χ * r)
  have hk : 0 ≤ K := by unfold K frozenCost histories; positivity
  have he : q = 2*s := by
    unfold q
    rw [Fintype.card_congr ι,Fintype.card_sum,Fintype.card_fin,two_mul]
  let Bad (g : H) (S : Finset (Index b tail)) (i : Index b tail) (y : Both Ω s) :=
    owner i ≠ .inl g ∧ i ∉ S ∧ S.card ≤ q/4 ∧
      v (paired ι y i) ∈ danger v G L g S (paired ι y) U ξ σ (2*τ)
  have hh (g S i) : probability (P.conditioned hs.2.1) (Bad g S i) ≤ K := by
    by_cases h : owner i ≠ .inl g ∧ i ∉ S ∧ S.card ≤ q/4
    · have hsize : s ≤ 4*(s-((revealed g S).card+1)) := by
        have := revealed_card g S
        have := hb g
        omega
      apply le_trans _ (exposed P v ι i (revealed g S)
        (fun z => danger v G L g S z U ξ σ (2*τ))
        hs (hidden g S h.1 h.2.1) hsize ha hr
        (fun z y => danger_past v G L g S z y)
        (fun z => danger_cost v G L g S z (hb g) hB (hl g _) c))
      exact prob_mono _ fun _ hy => hy.2.2.2
    · have hn (y) : ¬ Bad g S i y := fun hy => h ⟨hy.1,hy.2.1,hy.2.2.1⟩
      simpa [probability,hn] using hk
  let Q := P.conditioned hs.2.1
  have ht := union_all Q _ (fun g => union_all Q _ (fun S => union_all Q _ (hh g S)))
  have hp (y : Both Ω s) (h : ¬ Clean v G L (paired ι y) U ξ σ (2*τ)) :
      ∃ g S i, Bad g S i y := by
    unfold Clean at h
    push Not at h
    exact h
  apply ((prob_mono Q hp).trans ht).trans
  rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (by positivity)

end
end Erdos82.Rows.Hulls.Menus

end MenusPart

section MenuTheoremPart

/-! # The feedback theorem for arbitrary local lists of candidate laws -/

namespace Erdos82.Rows.Hulls.Menus
open Finset Real Groups Feedback Batch Condition
open scoped Classical
noncomputable section

variable {V Ω H : Type} [Fintype V] [Fintype H] [DecidableEq H]
    {B tail s N : ℕ} {l δ τ ξ σ κ χ r ε : ℝ} {U : Finset V} {b : H → ℕ}
    (v : Ω → V) (G : SimpleGraph V)
    (L : ∀ g, (Fin (b g) → Ω) → Finset (TupleLaws V))
    (g : H) (S : Finset (Index b tail)) (z : Index b tail → Ω)

variable {K e : ℝ} 

def Success (U : Finset V) (B : ℕ) (ξ e K C : ℝ) :=
  ∀ (F : ∀ g, Finset (Fin (b g))) (ν : ∀ g, Cut.Law (Fin (width (F g)) → V))
    (W : Finset V) (p : ℝ) (t : Index b tail → ℤ),
    (∀ g, (⟨width (F g),ν g⟩ : TupleLaws V) ∈ L g (block z g)) →
    (∀ g, 0 < width (F g) ∧ width (F g) ≤ b g) →
    (∀ g, On U (ν g).wt) → (∀ g, Groups.Spread (ν g) U.card ξ) →
    (∀ g Y, 0 < (ν g).wt Y → Function.Injective Y) →
    (∀ i ∈ frozen F tail, v (z i) ∈ U) →
    Set.InjOn (v ∘ z) (frozen F tail) →
    (∀ i ∈ frozen F tail, v (z i) ∉ W) → (W.card:ℝ) ≤ K * log U.card →
    Room F tail B e p →
    (∀ i, |(t i:ℝ) - p*(Fintype.card (Index b tail)-1:ℝ)| ≤
      e*Fintype.card (Index b tail)/100) →
    ∃ Y : ∀ g, Fin (width (F g)) → V, (∀ i, gather F (v ∘ z) Y i ∉ W) ∧
      (∀ g, 0 < (ν g).wt (Y g)) ∧ Function.Injective (gather F (v ∘ z) Y) ∧
      ∀ i, |t i - ∑ j, Assembly.adjacency G (gather F (v ∘ z) Y i) (gather F (v ∘ z) Y j)| ≤
        ⌈C + 2*B + 3⌉

set_option maxHeartbeats 1500000 in
theorem clean_success (hc : Clean v G L z U ξ σ (2*τ))
    (hq : Fintype.card H ≤ Fintype.card (Index b tail))
    (c : Profile G U (Fintype.card (Index b tail)) B δ l τ ξ κ σ)
    (ht : 0 ≤ τ) (he : 2*τ < e) (he' : e ≤ 1) (hs' : σ ≤ 1/2)
    (hlog : 4*(K*B)/(1/4)^2 ≤ log U.card) (hx : ξ ≤ 1/4) :
    Success v G L z U B ξ e K (Batch.limit B (2*τ) e) := by
  intro F ν W p t hm hw hu hs hi hf hj ha hz hR hr
  let d := Fintype.equivFinOfCardEq (α := ↥(frozen F tail)) (Fintype.card_coe _)
  have hn : (frozen F tail).card ≤ Fintype.card (Index b tail)/4 := by
    have hh := hR.small.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) he')
    have h' : (50:ℕ)*(frozen F tail).card ≤ Fintype.card (Index b tail) := by exact_mod_cast hh
    omega
  have hh : FrozenTests F d G (v ∘ z) ν σ (2*τ) := by
    intro i g hg
    let S := (earlier F d (d i).val).filter (fun j => owner j ≠ .inl g)
    have hsub : S ⊆ frozen F tail := by
      intro j h
      exact (earlier_iff F d |>.mp (mem_filter.mp h).1).choose
    have hne : i.val ∉ S := by
      intro h
      obtain ⟨_,h'⟩ := (earlier_iff F d).mp (mem_filter.mp h).1
      exact lt_irrefl _ h'
    by_contra hb
    apply hc g S i.val hg hne ((card_le_card hsub).trans hn)
    apply mem_biUnion.mpr
    exact ⟨_,mem_filter.mpr ⟨hm g,(hw g).2,hs g,hu g⟩,mem_filter.mpr ⟨hf _ i.property,hb⟩⟩
  have h := profile_avoiding F (Fintype.equivFin H) d G (v ∘ z) ν W ha hj hh
    (fun g => ⟨(hw g).1,(hw g).2.trans (hR.short g)⟩) hq c hu hs hi
    hR.length ht he he' hs' hz hlog hx
  exact choose_clear G (v ∘ z) F ν t h hR hr

variable [Fintype Ω] {J C : Type} [AddCommGroup C] [Fintype C]
    (P : Model Ω J C) (ι : Index b tail ≃ Fin s ⊕ Fin s)

/-- One exceptional event for all choices from the lists, frozen sets, target
degrees and additional forbidden sets. Properties fixed on the support of a
candidate law hold for the chosen tuple because it has positive probability. -/
theorem feedback_theorem (hs : GoodScale P.collision N s ε)
    (hb : ∀ g, b g ≤ B) (hB : 0 < B) (hlen : 4*(B+1) ≤ s)
    (hq : Fintype.card H ≤ Fintype.card (Index b tail))
    (ha : ∀ y, probability P.law (fun x => v x = y) ≤ r) (hr : 0 ≤ r)
    (hl : ∀ g t, ((L g t).card:ℝ) ≤ exp (χ*log U.card))
    (c : Profile G U (Fintype.card (Index b tail)) B δ l τ ξ κ σ)
    (ht : 0 ≤ τ) (he : 2*τ < e) (he' : e ≤ 1) (hs' : σ ≤ 1/2)
    (hlog : 4*(K*B)/(1/4)^2 ≤ log U.card) (hx : ξ ≤ 1/4) :
    probability (P.conditioned hs.2.1) (fun y =>
      ¬ Success v G L (paired ι y) U B ξ e K (Batch.limit B (2*τ) e)) ≤
      totalCost U.card (Fintype.card (Index b tail)) B N δ χ r ε := by
  apply le_trans _ (clean_probability v G L P ι hs hb hB hlen hq ha hr hl c)
  exact prob_mono _ fun _ hy hc => hy (clean_success v G L _ hc hq c ht he he' hs' hlog hx)

end
end Erdos82.Rows.Hulls.Menus

end MenuTheoremPart

section FeedbackCostPart

/-! # A vanishing exceptional probability and an explicit feasible profile -/

namespace Erdos82.Rows.Hulls
open Finset Real Groups Exposure
open scoped Classical
noncomputable section

variable {n q B N : ℕ} {δ γ ξ χ α : ℝ}

theorem frozen_cost_decay (hd : 0 < δ) (hd' : δ ≤ 1) (hx : ξ ≤ δ/64)
    (hc : χ ≤ δ/64) (ha : α*N ≤ δ/64*log n)
    (hq : (q:ℝ)*(B+1:ℝ) ≤ δ/64*log n) (hn : 4/(δ/64)^2 ≤ log n) :
    totalCost n q B N δ χ (2*(n:ℝ)^(ξ-1)) α ≤ exp (-(δ/8)*log n) := by
  let γ := δ/64
  have hg : 0 < γ := by unfold γ; positivity
  have hu : γ ≤ 1 := by unfold γ; linarith
  have hl := log_natCast_nonneg n
  have ht : 4 ≤ γ*log n := by
    apply le_trans ((div_le_iff₀ (by positivity : 0 < (δ/64)^2)).mp hn)
    change log n * γ^2 ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hg.le hu (by decide : 2 ≠ 0)) hl
  have hpos : (0:ℝ) < n := by
    have hh : 0 < log n := pos_of_mul_pos_right (by linarith only [ht] : 0 < γ*log n) hg.le
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hh
    exact lt_irrefl _ hh
  have heq : (q:ℝ) ≤ γ*log n := by
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by simp : (1:ℝ) ≤ B+1)).trans hq
  have hlin : (q:ℝ) ≤ exp (γ*log n) := by
    linarith only [heq,add_one_le_exp (γ*log n)]
  have he : (2:ℝ)^q ≤ exp (γ*log n) := by
    have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) h _).trans
    rw [← exp_nat_mul,mul_one]
    exact exp_le_exp.mpr heq
  have hα := exp_le_exp.mpr ha
  have hχ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hl)
  have ha' : 2*(n:ℝ)^(ξ-1) ≤ exp ((2*γ-1)*log n) := by
    rw [rpow_def_of_pos hpos]
    have h₂ : (2:ℝ) ≤ exp (γ*log n) := by linarith only [ht,add_one_le_exp (γ*log n)]
    apply (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    change ξ ≤ γ at hx
    linarith only [mul_le_mul_of_nonneg_right hx hl]
  let t := exp (γ*log n)
  have hh : totalCost n q B N δ χ (2*(n:ℝ)^(ξ-1)) α ≤
      t*(t*(t*(t*((t*(t*exp ((1-δ/4)*log n)))*exp ((2*γ-1)*log n))))) := by
    unfold totalCost frozenCost t
    have h₁ := history_count_exp hq
    have hn' : 0 ≤ histories q B := by unfold histories; positivity
    gcongr
  apply hh.trans
  unfold t
  simp only [← exp_add]
  unfold γ
  rw [exp_le_exp]
  exact le_of_eq (by ring)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : Finset V} {l τ : ℝ}

omit [Fintype V] in
theorem profile_for_feedback (hB : 0 < B) (hd : 0 < δ) (hd' : δ ≤ 1) (hx : 0 < ξ)
    (hx' : ξ ≤ δ*τ/32) (ht : 0 < τ) (ht' : τ ≤ 1) (hl : 0 < l) (hl' : l ≤ 1)
    (hG : NeighbourControl G U δ l)
    (hq : (q:ℝ) ≤ ratio B l δ ξ * log U.card) (hn : minimumLog B l δ ξ ≤ log U.card) :
    matrixMass B l ≤ 1/2 ∧ Profile G U q B δ l τ ξ (rowMass B l) (matrixMass B l) := by
  have hh := (minimumLog_spec B l δ ξ).2.1.trans hn
  have hp := lt_of_lt_of_le (by positivity : 0 < 64/δ) hh
  have hu : 8 ≤ δ*log U.card := by linarith only [(div_le_iff₀ hd).mp hh]
  constructor
  · have hs := rowMass_scaled hl hl' (Nat.zero_le B)
    simp only [pow_zero,one_mul] at hs
    exact (pow_le_of_le_one (rowMass_pos B hl).le (rowMass_unit B hl hl') hB.ne').trans hs.le
  refine ⟨matrixMass_pos B hl,matrixMass_unit B hl hl',hx.le,
    matrixMass_power hl hq,?_,fun a ha => room_bound ha hd hd' hx' ht' hq hn⟩
  intro a ha b hb
  have hr : Setting G U b δ l τ (4*ξ) (rowMass B l) :=
    ⟨hG,hp,hd,hl,hl',ht,by linarith only [hx',hx],cutoff_strict hd' hu,
      trials_le hb hl hd hn,rowMass_scaled hl hl' hb⟩
  exact ⟨hr,by linarith only [hx],matrixMass_shift hl hx hn,rowMass_pos B hl,
    rowMass_unit B hl hl',rowMass_likely hl hl' hb,
    pow_le_pow_of_le_one (rowMass_pos B hl).le (rowMass_unit B hl hl') ha,
    by linarith only [hx',hx],defect_le ha hb hl hl' hd hd' hn⟩

end
end Erdos82.Rows.Hulls

end FeedbackCostPart

section MenuExplicitPart

/-! # Quantitative feedback for any local choice of candidate lists -/

namespace Erdos82.Rows.Hulls.Menus
open Finset Real Groups Feedback Batch Condition Exposure
open scoped Classical
noncomputable section

variable {V Ω H : Type} [Fintype V] [Fintype Ω] [Fintype H] [DecidableEq H]
    {B tail s N : ℕ} {l δ τ ξ σ κ χ r ε : ℝ} {U : Finset V} {b : H → ℕ}
    (v : Ω → V) (G : SimpleGraph V)
    (L : ∀ g, (Fin (b g) → Ω) → Finset (TupleLaws V))
    (g : H) (S : Finset (Index b tail)) (z : Index b tail → Ω)

variable {K e : ℝ} {J C : Type} [AddCommGroup C] [Fintype C]
    (P : Model Ω J C) (ι : Index b tail ≃ Fin s ⊕ Fin s)

/-- All choices from the lists use one event. The discrepancy bound
depends only on B, the target margin and the response margin. -/
theorem feedback_explicit (hs : GoodScale P.collision N s ε)
    (hb : ∀ g, b g ≤ B) (hB : 0 < B) (hlen : 4*(B+1) ≤ s)
    (hq : Fintype.card H ≤ Fintype.card (Index b tail))
    (ha : ∀ y, probability P.law (fun x => v x = y) ≤ 2*(U.card:ℝ)^(δ/100-1))
    (hlist : ∀ g t, ((L g t).card:ℝ) ≤ exp (χ*log U.card))
    (hd : 0 < δ) (hd' : δ ≤ 1) (hx : 0 < ξ) (hx' : ξ ≤ δ*τ/32)
    (ht : 0 < τ) (he : 2*τ < e) (he' : e ≤ 1)
    (hl : 0 < l) (hl' : l ≤ 1) (hG : NeighbourControl G U δ l)
    (hsize : (Fintype.card (Index b tail):ℝ) ≤ ratio B l δ ξ * log U.card)
    (hn : minimumLog B l δ ξ ≤ log U.card)
    (hlog : 4*(K*B)/(1/4)^2 ≤ log U.card)
    (hc : χ ≤ δ/64) (hα : ε*N ≤ δ/64*log U.card)
    (hscale : (Fintype.card (Index b tail):ℝ)*(B+1:ℝ) ≤ δ/64*log U.card)
    (hlarge : 4/(δ/64)^2 ≤ log U.card) :
    probability (P.conditioned hs.2.1) (fun y =>
      ¬ Success v G L (paired ι y) U B ξ e K (Batch.limit B (2*τ) e)) ≤
      exp (-(δ/8)*log U.card) := by
  have ht' : τ ≤ 1 := by linarith
  obtain ⟨hu,c⟩ := profile_for_feedback hB hd hd' hx hx' ht ht' hl hl' hG hsize hn
  have hu' : ξ ≤ 1/4 := by
    linarith only [hx',mul_le_of_le_one_left ht.le hd',ht']
  exact (feedback_theorem v G L P ι hs hb hB hlen hq ha (by positivity)
    hlist c ht.le he he' hu hlog hu').trans
    (frozen_cost_decay hd hd' (by linarith : δ/100 ≤ δ/64) hc hα hscale hlarge)

end
end Erdos82.Rows.Hulls.Menus

end MenuExplicitPart

/-! # Verification of the theorem statements and axiom dependencies -/

#print Erdos82.RegularOn
#print Erdos82.HasOrder
#print Erdos82.RamseyGraph
#print Erdos82.Realises
#print Erdos82.Far
#print Erdos82.Band
#print Erdos82.AvoidAt
#print Erdos82.AvoidWindow
#print Erdos82.FixedAvoid
#print Erdos82.QuantitativeAvoid
#print Erdos82.ManyLists
#print Erdos82.MainEstimate
#print Erdos82.MainTheorem
#print Erdos82.AllPrescribed
#print Erdos82.RamseyLists
#print Erdos82.SizesAt
#print Erdos82.CorollarySizes
#print Erdos82.FullUniform
#print Erdos82.ErdosQuestion
#print Erdos82.Rows.Hulls.Menus.Success
#print Erdos82.Feedback.Room

#check Erdos82.Rows.row_lemma
#check Erdos82.Rows.Groups.core_lemma
#print axioms torsion_PFR
#print axioms Erdos82.Rows.torsion_cover
#print axioms Erdos82.Rows.row_lemma
#print axioms Erdos82.Rows.Groups.core_lemma
#check Erdos82.Rows.bounded_torsion_cover
#check Erdos82.Rows.energy_lemma
#print axioms Erdos82.Rows.bounded_torsion_cover
#print axioms Erdos82.Rows.energy_lemma
#check Erdos82.uniform_rows
#print axioms Erdos82.uniform_rows
#check Erdos82.construction
#print axioms Erdos82.construction
#check Erdos82.lemma31
#print axioms Erdos82.lemma31
#check Erdos82.fixed_avoidance
#print axioms Erdos82.fixed_avoidance
#check Erdos82.quantitative_avoidance
#print axioms Erdos82.quantitative_avoidance
#check Erdos82.paper
#print axioms Erdos82.paper
#check Erdos82.main_theorem
#print axioms Erdos82.main_theorem
#check Erdos82.all_prescribed
#print axioms Erdos82.all_prescribed
#check Erdos82.ramsey_lists
#print axioms Erdos82.ramsey_lists
#check Erdos82.corollary_sizes
#print axioms Erdos82.corollary_sizes
#check Erdos82.full_uniform
#print axioms Erdos82.full_uniform
#check Erdos82.sharp_bound
#print axioms Erdos82.sharp_bound
#check Erdos82.subexponential
#print axioms Erdos82.subexponential
#check Erdos82.erdos82
#print axioms Erdos82.erdos82
#check Erdos82.erdos82_explicit
#print axioms Erdos82.erdos82_explicit
#check Erdos82.sharp_explicit
#print axioms Erdos82.sharp_explicit
#check Erdos82.regular_induced_subgraph
#print axioms Erdos82.regular_induced_subgraph
#print axioms Erdos82.Rows.Dual.fibre_character
#print axioms Erdos82.Rows.Dual.column_agreement
#print axioms Erdos82.Rows.Dual.root_mem
#print axioms Erdos82.Rows.Dual.root_level
#print axioms Erdos82.Rows.Dual.fibre_sub
#print axioms Erdos82.Rows.Dual.constant_rectangle
#print axioms Erdos82.Rows.Dual.biasCost_bound
#print axioms Erdos82.Rows.Dual.difference_scale
#print axioms Erdos82.Rows.Dual.above_mean
#print axioms Erdos82.Rows.Dual.character_pair
#print axioms Erdos82.Rows.Dual.moment_two
#print axioms Erdos82.Rows.Dual.rectangle_scale
#print axioms Erdos82.Rows.Dual.character_rectangle
#print axioms Erdos82.Rows.Dual.exact_duality
#print axioms Erdos82.Rows.Dual.cmean_convolution
#print axioms Erdos82.Rows.Dual.cmean_sums
#print axioms Erdos82.Rows.Dual.moment_even
#print axioms Erdos82.Rows.Dual.moment_to_atom
#print axioms Erdos82.Rows.coset_from_push
#print axioms Erdos82.Rows.dyadic_loss
#print axioms Erdos82.Rows.quotient_from_moment
#print axioms Erdos82.Rows.exact_quotient
#check Erdos82.Rows.Dual.duality_lemma
#print axioms Erdos82.Rows.Dual.duality_lemma
#check Erdos82.Rows.quotient_lemma
#print axioms Erdos82.Rows.quotient_lemma
#print axioms Erdos82.Rows.spread_cost
#print axioms Erdos82.Rows.spread_from_prediction
#print axioms Erdos82.Rows.Spread.generated_large
#print axioms Erdos82.Rows.digit_mod
#print axioms Erdos82.Rows.shrink_mono
#print axioms Erdos82.Rows.Prediction.of_dvd
#print axioms Erdos82.Rows.matrixRows_map
#print axioms Erdos82.Rows.matrixRows_mod
#print axioms Erdos82.Rows.projection_spread
#print axioms Erdos82.Rows.exact_projection
#print axioms Erdos82.Rows.matrix_errors
#print axioms Erdos82.Rows.errors_mod
#print axioms Erdos82.Rows.matrixRows_cost
#print axioms Erdos82.Rows.penalty_mono
#print axioms Erdos82.Rows.matrix_obstruction
#print axioms Erdos82.Rows.exact_predict
#check Erdos82.Rows.predict_lemma
#print axioms Erdos82.Rows.predict_lemma
#check Erdos82.Rows.projection_lemma
#print axioms Erdos82.Rows.projection_lemma
#print axioms Erdos82.Rows.matrixRows_factor
#print axioms Erdos82.Rows.Prediction.matrix
#print axioms Erdos82.Batch.entry_expansion
#print axioms Erdos82.Batch.matrix_dual
#print axioms Erdos82.Batch.Rich.mem_convexHull
#print axioms Erdos82.Batch.Rich.box_subset_convexHull
#print axioms Erdos82.Rows.Hulls.valid_finite
#print axioms Erdos82.Rows.Hulls.matrix_box
#print axioms Erdos82.Rows.Hulls.matrixOf_eq
#print axioms Erdos82.Rows.Hulls.matrix_event
#print axioms Erdos82.Rows.Hulls.row_box
#print axioms Erdos82.Rows.Hulls.row_hull_exceptions
#print axioms Erdos82.Rows.Hulls.cube_of_rich
#print axioms Erdos82.Rows.Hulls.matrix_hull_failure
#print axioms Erdos82.Rows.Hulls.criticalMass_twice
#print axioms Erdos82.Rows.Hulls.criticalMass_gt
#print axioms Erdos82.Rows.Hulls.criticalMass_le
#print axioms Erdos82.Rows.Hulls.criticalProduct_eq
#print axioms Erdos82.Rows.Hulls.critical_setting
#print axioms Erdos82.Rows.Hulls.critical_matrix_setting
#print axioms Erdos82.Rows.Hulls.finite_gap
#print axioms Erdos82.Rows.Hulls.stable_threshold
#print axioms Erdos82.Rows.Hulls.Stable.mass
#print axioms Erdos82.Rows.Hulls.Stable.row_cube
#print axioms Erdos82.Rows.Hulls.Stable.matrix_cube
#print axioms Erdos82.Rows.Hulls.risk_bound
#check Erdos82.Rows.Hulls.row_cube_bound
#print axioms Erdos82.Rows.Hulls.row_cube_bound
#check Erdos82.Rows.Hulls.matrix_cube_bound
#print axioms Erdos82.Rows.Hulls.matrix_cube_bound
#print axioms Erdos82.Feedback.rejection
#print axioms Erdos82.Feedback.forbidden_cost
#print axioms Erdos82.Feedback.keep_live
#print axioms Erdos82.Feedback.start_clear
#print axioms Erdos82.Feedback.Clear.step
#print axioms Erdos82.Feedback.tracks_avoiding
#check Erdos82.Feedback.profile_avoiding
#print axioms Erdos82.Feedback.profile_avoiding
#print axioms Erdos82.Feedback.choose_clear
#check Erdos82.Feedback.feedback_avoiding
#print axioms Erdos82.Feedback.feedback_avoiding
#check Erdos82.Rows.Hulls.clean_avoiding
#print axioms Erdos82.Rows.Hulls.clean_avoiding
#print axioms Erdos82.Rows.Hulls.Menus.danger_past
#print axioms Erdos82.Rows.Hulls.Menus.danger_cost
#print axioms Erdos82.Rows.Hulls.Menus.clean_probability
#print axioms Erdos82.Rows.Hulls.Menus.clean_success
#check Erdos82.Rows.Hulls.Menus.feedback_theorem
#print axioms Erdos82.Rows.Hulls.Menus.feedback_theorem
#print axioms Erdos82.Rows.Hulls.frozen_cost_decay
#print axioms Erdos82.Rows.Hulls.profile_for_feedback
#check Erdos82.Rows.Hulls.Menus.feedback_explicit
#print axioms Erdos82.Rows.Hulls.Menus.feedback_explicit
