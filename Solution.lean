module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Odd Pascal rows with a prescribed periodic weight

Extends the periodic Pascal modules on Ranbaixin's public A397501 branch.
The reflected bound drops all patterns with no fully selected reflection orbit
after normalization to a ratio greater than one half.
The underlying OEIS conjecture about unrestricted subsets remains outside this work.
Ranbaixin maintains the project. OpenAI Codex carried out the formalization.
-/
@[expose] public section

namespace A397501ExpZeros

open Finset Set

/-- An exponential polynomial with exponents indexed by a finite set of real numbers. -/
noncomputable def expSum (s : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ r ∈ s, c r * Real.exp (r * x)

private theorem mul_exp_shift (s : Finset ℝ) (c : ℝ → ℝ) (a x : ℝ) :
    expSum s c x * Real.exp (-a * x) = ∑ r ∈ s, c r * Real.exp ((r - a) * x) := by
  rw [expSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [sub_mul, sub_eq_add_neg, Real.exp_add, neg_mul, mul_assoc]

private theorem shifted_hasDerivAt (s : Finset ℝ) (c : ℝ → ℝ) (a x : ℝ) :
    HasDerivAt (fun y ↦ ∑ r ∈ s, c r * Real.exp ((r - a) * y))
      (∑ r ∈ s, (c r * (r - a)) * Real.exp ((r - a) * x)) x := by
  apply HasDerivAt.fun_sum
  intro r hr
  have hInner : HasDerivAt (fun y : ℝ ↦ (r - a) * y) (r - a) x := by
    simpa using (hasDerivAt_id x).const_mul (r - a)
  have h := ((Real.hasDerivAt_exp ((r - a) * x)).comp x hInner).const_mul (c r)
  simpa only [Function.comp_apply, mul_comm (Real.exp ((r - a) * x)) (r - a),
    ← mul_assoc] using h

private theorem zeros_of_nonzero_coefficients (s : Finset ℝ) (c : ℝ → ℝ)
    (hs : s.Nonempty) (hc : ∀ r ∈ s, c r ≠ 0) :
    ∃ z : Finset ℝ, (∀ x, x ∈ z ↔ expSum s c x = 0) ∧ z.card < s.card := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · refine ⟨∅, ?_, by simp⟩
      intro x
      simp [expSum, hc a (by simp), Real.exp_ne_zero]
    let d : ℝ → ℝ := fun r ↦ c r * (r - a)
    have hd (r : ℝ) (hr : r ∈ s) : d r ≠ 0 :=
      mul_ne_zero (hc r (mem_insert_of_mem hr)) (sub_ne_zero.mpr (by rintro rfl; exact ha hr))
    obtain ⟨zd, hzd, hcard⟩ := ih d hs' hd
    let f : ℝ → ℝ := fun x ↦ ∑ r ∈ insert a s, c r * Real.exp ((r - a) * x)
    have hf (x : ℝ) :
        HasDerivAt f (expSum s d x * Real.exp (-a * x)) x := by
      rw [mul_exp_shift]
      have h := shifted_hasDerivAt (insert a s) c a x
      rw [Finset.sum_insert ha] at h
      simpa [d, f] using h
    have hbound (z : Finset ℝ) (hz : ∀ x ∈ z, expSum (insert a s) c x = 0) :
        z.card ≤ zd.card + 1 := by
      apply Finset.card_le_of_interleaved
      intro x hx y hy hxy _
      have hx0 : f x = 0 := by rw [show f x = _ from (mul_exp_shift (insert a s) c a x).symm,
        hz x hx, zero_mul]
      have hy0 : f y = 0 := by rw [show f y = _ from (mul_exp_shift (insert a s) c a y).symm,
        hz y hy, zero_mul]
      obtain ⟨w, hinterval, hw⟩ := exists_hasDerivAt_eq_zero hxy
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (hx0.trans hy0.symm)
        (fun x _ ↦ hf x)
      refine ⟨w, (hzd w).mpr ?_, hinterval.1, hinterval.2⟩
      exact (mul_eq_zero.mp hw).resolve_right (Real.exp_ne_zero _)
    let zeros := {x | expSum (insert a s) c x = 0}
    have hfinite : zeros.Finite := by
      by_contra hinf
      obtain ⟨w, hw, hwf, hn⟩ :=
        (show zeros.Infinite from hinf).exists_subset_ncard_eq (zd.card + 2)
      have hb := hbound hwf.toFinset (fun x hx ↦ hw (hwf.mem_toFinset.mp hx))
      rw [Set.ncard_eq_toFinset_card w hwf] at hn
      omega
    refine ⟨hfinite.toFinset, fun x ↦ hfinite.mem_toFinset, ?_⟩
    have hb := hbound hfinite.toFinset (fun x hx ↦ hfinite.mem_toFinset.mp hx)
    rw [Finset.card_insert_of_notMem ha]
    omega

/-- An exponential polynomial that is nonzero at zero has fewer distinct real
zeros than exponents. -/
theorem finite_zeros_lt_card (s : Finset ℝ) (c : ℝ → ℝ)
    (hc : (∑ r ∈ s, c r) ≠ 0) :
    ∃ z : Finset ℝ, (∀ x, x ∈ z ↔ expSum s c x = 0) ∧ z.card < s.card := by
  classical
  let t := s.filter (fun r ↦ c r ≠ 0)
  have ht : t.Nonempty := by
    by_contra he
    apply hc
    apply Finset.sum_eq_zero
    intro r hr
    by_contra h
    exact he ⟨r, Finset.mem_filter.mpr ⟨hr, h⟩⟩
  obtain ⟨z, hz, hcard⟩ := zeros_of_nonzero_coefficients t c ht
    (fun r hr ↦ (Finset.mem_filter.mp hr).2)
  refine ⟨z, fun x ↦ (hz x).trans ?_, hcard.trans_le (Finset.card_filter_le _ _)⟩
  have hsum : expSum t c x = expSum s c x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hrt
    have hr0 : c r = 0 := by
      by_contra he
      exact hrt (Finset.mem_filter.mpr ⟨hr, he⟩)
    simp [hr0]
  rw [hsum]

end A397501ExpZeros

namespace A397501Spectral

open Finset Filter
open scoped Topology InnerProductSpace

private theorem power_sum_representation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ)
    (v : E) (hker : ∀ u, T u = 0 → ⟪u, v⟫_ℝ = 0) (L : E →ₗ[ℝ] ℝ) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), s.card ≤ Module.finrank ℝ E ∧
      (∀ r ∈ s, 0 < r) ∧ ∀ m : ℕ, L ((T ^ m) v) = ∑ r ∈ s, c r * r ^ m := by
  classical
  let n := Module.finrank ℝ E
  let hn : Module.finrank ℝ E = n := rfl
  let B := hT.eigenvectorBasis hn
  let rates := hT.eigenvalues hn
  have hnonneg (i : Fin n) : 0 ≤ rates i := by
    have h := hpos (B i)
    change 0 ≤ ⟪T (hT.eigenvectorBasis hn i), B i⟫_ℝ at h
    rw [hT.apply_eigenvectorBasis, real_inner_smul_left] at h
    simpa [rates, B] using h
  have hvanish (i : Fin n) (hi : rates i = 0) : B.repr v i = 0 := by
    have hz : T (B i) = 0 := by
      change T (hT.eigenvectorBasis hn i) = 0
      simp [hT.apply_eigenvectorBasis, show hT.eigenvalues hn i = 0 from hi]
    simpa [OrthonormalBasis.repr_apply_apply] using hker (B i) hz
  have hiter (m : ℕ) (i : Fin n) : B.repr ((T ^ m) v) i = rates i ^ m * B.repr v i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ']
      change (hT.eigenvectorBasis hn).repr (T ((T ^ m) v)) i = _
      rw [hT.eigenvectorBasis_apply_self_apply]
      change rates i * B.repr ((T ^ m) v) i = _
      rw [ih, mul_assoc]
  let coeff : Fin n → ℝ := fun i => (B.repr v i) * L (B i)
  let inds := univ.filter (fun i : Fin n => 0 < rates i)
  let rset := inds.image rates
  let c : ℝ → ℝ := fun r => ∑ i ∈ inds with rates i = r, coeff i
  have hformula (m : ℕ) : L ((T ^ m) v) = ∑ r ∈ rset, c r * r ^ m := by
    have hexpand (x : E) : x = ∑ i, (B.repr x i) • B i := by
      simpa using (B.sum_repr_symm (B.repr x)).symm
    calc
      L ((T ^ m) v) = ∑ i, coeff i * (rates i) ^ m := by
        conv_lhs => rw [hexpand ((T ^ m) v)]
        simp only [map_sum, map_smul, smul_eq_mul]
        apply Fintype.sum_congr
        intro i
        dsimp only [coeff]
        rw [hiter]
        ring
      _ = ∑ i ∈ inds, coeff i * (rates i) ^ m := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hnot
        have hz : rates i = 0 := by
          by_contra hp
          exact hnot (mem_filter.mpr ⟨hi, lt_of_le_of_ne (hnonneg i) (Ne.symm hp)⟩)
        simp [coeff, hvanish i hz]
      _ = ∑ r ∈ rset, c r * r ^ m := by
        rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem rates hi)]
        apply sum_congr rfl
        intro r hr
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
  have hpos' : ∀ r ∈ rset, 0 < r := by
    intro r hr
    rcases mem_image.mp hr with ⟨i, hi, rfl⟩
    exact (mem_filter.mp hi).2
  have hsize : rset.card ≤ n := by
    calc
      rset.card ≤ inds.card := Finset.card_image_le
      _ ≤ (univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  exact ⟨rset, c, hsize, hpos', hformula⟩

/-- The number of vanishing iterates of a nonzero observation is strictly
less than the ambient dimension. -/
theorem observation_zeros_lt_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ)
    (v : E) (hker : ∀ u, T u = 0 → ⟪u, v⟫_ℝ = 0)
    (L : E →ₗ[ℝ] ℝ) (hstart : L v ≠ 0) :
    ∃ z : Finset ℕ, (∀ m, m ∈ z ↔ L ((T ^ m) v) = 0) ∧
      z.card < Module.finrank ℝ E := by
  classical
  obtain ⟨s, c, hsize, hs, hformula⟩ := power_sum_representation T hT hpos v hker L
  let exponents := s.image Real.log
  let coeff : ℝ → ℝ := fun r ↦ c (Real.exp r)
  have href (m : ℕ) :
      L ((T ^ m) v) = A397501ExpZeros.expSum exponents coeff (m : ℝ) := by
    rw [hformula, A397501ExpZeros.expSum, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro r hr
      dsimp [coeff]
      rw [mul_comm (Real.log r) (m : ℝ), Real.exp_nat_mul, Real.exp_log (hs r hr)]
    · intro r hr u hu he
      exact Real.strictMonoOn_log.injOn (hs r hr) (hs u hu) he
  have hcoeff : (∑ r ∈ exponents, coeff r) ≠ 0 := by
    have he : L v = ∑ r ∈ exponents, coeff r := by
      simpa [A397501ExpZeros.expSum] using href 0
    exact he ▸ hstart
  obtain ⟨z, hz, hcard⟩ := A397501ExpZeros.finite_zeros_lt_card exponents coeff hcoeff
  let f : ℕ → ℝ := fun m ↦ (m : ℝ)
  have hinj : Function.Injective f := Nat.cast_injective
  refine ⟨z.preimage f hinj.injOn, ?_, ?_⟩
  · intro m
    rw [Finset.mem_preimage, hz, href]
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans_lt
      (hcard.trans_le (Finset.card_image_le.trans hsize))

end A397501Spectral

namespace A397501Periodic

open Finset Filter
open scoped InnerProductSpace

variable {q : ℕ} [NeZero q]

private abbrev E (q : ℕ) := EuclideanSpace ℝ (ZMod q)

private noncomputable def move (k : ZMod q) : E q →ₗ[ℝ] E q where
  toFun x := WithLp.toLp 2 fun j => x (j - k)
  map_add' x y := by ext j; rfl
  map_smul' r x := by ext j; rfl

omit [NeZero q] in
@[simp] private theorem move_apply (k : ZMod q) (x : E q) (j : ZMod q) :
    move k x j = x (j - k) := rfl

omit [NeZero q] in
@[simp] private theorem move_zero : move (0 : ZMod q) = 1 := by
  ext x j
  simp

omit [NeZero q] in
private theorem move_mul (a b : ZMod q) : move a * move b = move (a + b) := by
  ext x j
  simp [Module.End.mul_apply, sub_add_eq_sub_sub]

omit [NeZero q] in
private theorem move_pow (a : ZMod q) (n : ℕ) : move a ^ n = move ((n : ZMod q) * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, move_mul, Nat.cast_succ, add_mul, one_mul]

private theorem move_adjoint (a : ZMod q) : (move a).adjoint = move (-a) := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply, move_apply, sub_neg_eq_add, RCLike.inner_apply, RCLike.conj_to_real]
  have h := Equiv.sum_comp (Equiv.addRight a) (fun j => y (j - a) * x j)
  change (∑ j, y (j + a - a) * x (j + a)) = _ at h
  simpa only [add_sub_cancel_right] using h

private noncomputable def M : E q →ₗ[ℝ] E q := move (1 : ZMod q) + 1

private noncomputable def step : E q →ₗ[ℝ] E q :=
  (M (q := q)) * (M (q := q)).adjoint

private noncomputable def delta (j : ZMod q) : E q := EuclideanSpace.single j 1

private noncomputable def start : E q := M (delta (0 : ZMod q))

private noncomputable def observe (c : ZMod q → ℝ) : E q →ₗ[ℝ] ℝ where
  toFun x := ∑ j, c j * x j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [← mul_sum, mul_left_comm]

set_option maxHeartbeats 1000000 in
private theorem step_symmetric : (step (q := q)).IsSymmetric := by
  intro x y
  let A := M (q := q)
  calc
    ⟪step x, y⟫_ℝ = ⟪A.adjoint x, A.adjoint y⟫_ℝ :=
      (LinearMap.adjoint_inner_right A (A.adjoint x) y).symm
    _ = ⟪x, step y⟫_ℝ := LinearMap.adjoint_inner_left A (A.adjoint y) x

private theorem step_nonneg (x : E q) : 0 ≤ ⟪step x, x⟫_ℝ := by
  change 0 ≤ ⟪M (M.adjoint x), x⟫_ℝ
  rw [← LinearMap.adjoint_inner_right]
  exact real_inner_self_nonneg

private theorem start_kernel (x : E q) (h : step x = 0) :
    ⟪x, start⟫_ℝ = 0 := by
  have hz : M.adjoint x = 0 := by
    have hz : ⟪M.adjoint x, M.adjoint x⟫_ℝ = 0 := by
      rw [LinearMap.adjoint_inner_right, show M (M.adjoint x) = 0 from h]
      simp
    exact inner_self_eq_zero.mp hz
  change ⟪x, M (delta 0)⟫_ℝ = 0
  rw [← LinearMap.adjoint_inner_left (M (q := q)) (delta 0) x, hz]
  simp

private theorem observe_delta (c : ZMod q → ℝ) (a b : ZMod q) :
    observe c (move a (delta b)) = c (b + a) := by
  change ∑ j, c j * (move a (delta b)) j = _
  simp only [move_apply, delta, PiLp.single_apply, sub_eq_iff_eq_add]
  simp [mul_ite]

private theorem observe_start (c : ZMod q → ℝ) :
    observe c (start (q := q)) = c 0 + c 1 := by
  change observe c ((move 1 + 1) (delta 0)) = _
  rw [LinearMap.add_apply, map_add, Module.End.one_apply, observe_delta, zero_add]
  have h := observe_delta c 0 0
  rw [move_zero, Module.End.one_apply, zero_add] at h
  rw [h, add_comm]

private theorem step_eq : (step (q := q)) = (move (-1 : ZMod q)) * M ^ 2 := by
  have h : M.adjoint = move (-1 : ZMod q) * M := by
    simp only [M, map_add, move_adjoint, LinearMap.adjoint_one, mul_add, mul_one, move_mul]
    rw [neg_add_cancel, move_zero, add_comm]
  rw [step, h]
  have hcomm : Commute (M (q := q)) (move (-1 : ZMod q)) := by
    refine (show Commute (move (1 : ZMod q)) (move (-1 : ZMod q)) from
      by simp [Commute, SemiconjBy, move_mul, add_comm]).add_left (Commute.one_left _)
  rw [← mul_assoc, hcomm.eq, mul_assoc, pow_two]

private theorem iterate_eq (m : ℕ) :
    (step ^ m) (start (q := q)) = (move (-(m : ZMod q)) * (M (q := q)) ^ (2 * m + 1) : E q →ₗ[ℝ] E q) (delta 0) := by
  have hc : Commute (move (-1 : ZMod q)) (M (q := q)) := by
    refine (show Commute (move (-1 : ZMod q)) (move (1 : ZMod q)) from
      by simp [Commute, SemiconjBy, move_mul, add_comm]).add_right (Commute.one_right _)
  rw [step_eq, (hc.pow_right 2).mul_pow, move_pow, ← pow_mul, mul_neg, mul_one]
  rw [pow_succ (M (q := q)) (2 * m)]
  rfl

omit [NeZero q] in
private theorem binomial (n : ℕ) :
    M (q := q) ^ n = ∑ j ∈ range (n + 1), n.choose j • move (j : ZMod q) := by
  rw [M, (Commute.one_right (move (1 : ZMod q))).add_pow]
  simp only [one_pow, mul_one, move_pow, nsmul_eq_mul]
  apply sum_congr rfl
  intro j hj
  exact (Nat.cast_commute (n.choose j) (move (j : ZMod q))).symm.eq

private theorem observation_formula (c : ZMod q → ℝ) (m : ℕ) :
    observe c ((step ^ m) (start (q := q))) =
      ∑ j ∈ range (2 * m + 2), ((2 * m + 1).choose j : ℝ) * c ((j : ZMod q) - (m : ZMod q)) := by
  rw [iterate_eq, binomial]
  simp only [mul_sum, LinearMap.sum_apply, map_sum]
  apply sum_congr rfl
  intro j hj
  rw [← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, LinearMap.smul_apply, map_smul, smul_eq_mul,
    move_mul, observe_delta, zero_add, neg_add_eq_sub]

/-- Weight of the indices selected by a mask of residue classes in an odd row. -/
noncomputable def residueWeight (m : ℕ) (b : ZMod q → Bool) : ℝ :=
  ∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
    ((2 * m + 1).choose j : ℝ)

private def ratioContrast (ρ : ℝ) (b : ZMod q → Bool) (j : ZMod q) : ℝ :=
  if b j then 1 - ρ else -ρ

private theorem row_total (m : ℕ) :
    (∑ j ∈ range (2 * m + 2), ((2 * m + 1).choose j : ℝ)) = 2 ^ (2 * m + 1) := by
  exact_mod_cast Nat.sum_range_choose (2 * m + 1)

private theorem ratio_observation (ρ : ℝ) (b : ZMod q → Bool) (m : ℕ) :
    observe (ratioContrast ρ (fun a ↦ b (a + (m : ZMod q)))) ((step ^ m) start) =
      residueWeight m b - ρ * 2 ^ (2 * m + 1) := by
  rw [observation_formula, residueWeight, sum_filter, ← row_total m, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [ratioContrast, sub_add_cancel]
  split <;> ring

private theorem initial_ratio_bias (ρ : ℝ) (b : ZMod q → Bool)
    (h0 : 0 < ρ) (h1 : ρ < 1) (hh : ρ ≠ 1 / 2) :
    observe (ratioContrast ρ b) start ≠ 0 := by
  rw [observe_start]
  simp only [ratioContrast]
  split_ifs <;> intro h <;> first | linarith | exact hh (by linarith)

/-- For any ratio strictly between zero and one other than one half, the odd
rows with a residue-class subset of that ratio form a finite set. Its size
is at most the number of nonconstant masks times the dimension minus one. -/
theorem finite_ratio_rows_card_le (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hh : ρ ≠ 1 / 2) :
    ∃ z : Finset ℕ,
      (∀ m, m ∈ z ↔ ∃ b : ZMod q → Bool, residueWeight m b = ρ * 2 ^ (2 * m + 1)) ∧
      z.card ≤ (2 ^ q - 2) * (q - 1) := by
  classical
  have hz (b : ZMod q → Bool) :=
    A397501Spectral.observation_zeros_lt_finrank step step_symmetric step_nonneg
      start start_kernel (observe (ratioContrast ρ b)) (initial_ratio_bias ρ b h0 h1 hh)
  choose roots mem_roots bound_roots using hz
  let b0 : ZMod q → Bool := fun _ ↦ false
  let b1 : ZMod q → Bool := fun _ ↦ true
  let masks : Finset (ZMod q → Bool) := (univ.erase b0).erase b1
  have hmem (b : ZMod q → Bool) : b ∈ masks ↔ b ≠ b0 ∧ b ≠ b1 := by
    simp [masks, and_comm]
  have hnot : b1 ≠ b0 := by
    intro h
    have hv := congrFun h (0 : ZMod q)
    simp [b0, b1] at hv
  have hmasks : masks.card = 2 ^ q - 2 := by
    have hb0 : b0 ∈ (univ : Finset (ZMod q → Bool)) := mem_univ _
    have hb1 : b1 ∈ (univ : Finset (ZMod q → Bool)).erase b0 :=
      mem_erase.mpr ⟨hnot, mem_univ _⟩
    dsimp only [masks]
    rw [card_erase_of_mem hb1, card_erase_of_mem hb0, card_univ]
    simp [ZMod.card, Nat.sub_sub]
  refine ⟨masks.biUnion roots, ?_, ?_⟩
  · intro m
    rw [mem_biUnion]
    constructor
    · rintro ⟨b, hb, hm⟩
      let translated : ZMod q → Bool := fun a ↦ b (a - (m : ZMod q))
      refine ⟨translated, sub_eq_zero.mp ?_⟩
      rw [← ratio_observation]
      have hinverse : (fun a ↦ translated (a + (m : ZMod q))) = b := by
        funext a
        simp [translated]
      rw [hinverse]
      exact (mem_roots b m).mp hm
    · rintro ⟨b, hb⟩
      let shifted : ZMod q → Bool := fun a ↦ b (a + (m : ZMod q))
      refine ⟨shifted, (hmem shifted).mpr ⟨?_, ?_⟩, (mem_roots shifted m).mpr ?_⟩
      · intro h
        have he : b = b0 := by
          funext a
          simpa [shifted, b0] using congrFun h (a - (m : ZMod q))
        have hp : 0 < ρ * (2 : ℝ) ^ (2 * m + 1) := by positivity
        rw [he] at hb
        simp [residueWeight, b0] at hb
        linarith
      · intro h
        have he : b = b1 := by
          funext a
          simpa [shifted, b1] using congrFun h (a - (m : ZMod q))
        have hp : 0 < (2 : ℝ) ^ (2 * m + 1) := by positivity
        rw [he] at hb
        simp [residueWeight, b1, row_total] at hb
        nlinarith [mul_pos (sub_pos.mpr h1) hp]
      · exact (ratio_observation ρ b m).trans (sub_eq_zero.mpr hb)
  · calc
      (masks.biUnion roots).card ≤ masks.card * (q - 1) := by
        apply card_biUnion_le_card_mul
        intro b hb
        have he : (roots b).card < q := by
          simpa [E, finrank_euclideanSpace, ZMod.card] using bound_roots b
        omega
      _ = (2 ^ q - 2) * (q - 1) := by rw [hmasks]

/- Restriction to the reflection-invariant subspace. -/
private def mirrorSpace (q : ℕ) : Submodule ℝ (E q) where
  carrier := {x | ∀ i, x (1 - i) = x i}
  zero_mem' := fun _ => rfl
  add_mem' := fun {_ _} ha hb i => congrArg₂ (· + ·) (ha i) (hb i)
  smul_mem' := fun c _ ha i => congrArg (c * ·) (ha i)

private theorem mirror_cover (j : ZMod q) :
    (∃ i : Fin (q / 2), j = (i.val : ZMod q) + 1 ∨ j = -(i.val : ZMod q)) ∨
    (q % 2 = 1 ∧ j = ((q / 2 : ℕ) : ZMod q) + 1 ∧ j = 1 - j) := by
  let a := (j - 1).val
  have ha : a < q := ZMod.val_lt _
  have hj : j = (a : ZMod q) + 1 := (sub_eq_iff_eq_add.mp (ZMod.natCast_zmod_val (j - 1)).symm)
  let b := q - 1 - a
  have hb : a + 1 + b = q := by omega
  have hx : j = -(b : ZMod q) := by
    rw [eq_neg_iff_add_eq_zero, hj, ← Nat.cast_add_one, ← Nat.cast_add, hb, ZMod.natCast_self]
  by_cases h : a < q / 2
  · exact .inl ⟨⟨a, h⟩, Or.inl hj⟩
  by_cases g : b < q / 2
  · exact .inl ⟨⟨b, g⟩, Or.inr hx⟩
  have hmid : a = q / 2 := by omega
  have he : a = b := by omega
  refine .inr ⟨by omega, hmid ▸ hj, ?_⟩
  rw [hj, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, ← hj, he, hx]

private theorem mirror_rank (q : ℕ) [NeZero q] :
    Module.finrank ℝ (mirrorSpace q) ≤ (q + 1) / 2 := by
  let f : mirrorSpace q →ₗ[ℝ] (Fin ((q + 1) / 2) → ℝ) :=
    { toFun := fun x i => x.val ((i.val : ZMod q) + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext j
    have g (a : ℕ) (ha : a < (q + 1) / 2) : x.val ((a : ZMod q) + 1) = y.val ((a : ZMod q) + 1) :=
      congrFun h ⟨a, ha⟩
    rcases mirror_cover j with ⟨i, rfl | rfl⟩ | ⟨hr, rfl, _⟩
    · exact g i.val (by omega)
    · have hx : ∀ j, x.val (1 - j) = x.val j := x.property
      have hy : ∀ j, y.val (1 - j) = y.val j := y.property
      simpa using (hx ((i.val : ZMod q) + 1)).trans ((g i.val (by omega)).trans (hy _).symm)
    · exact g _ (by omega)
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

omit [NeZero q] in
private theorem mirror_start : (start (q := q)) ∈ mirrorSpace q := by
  change ∀ j, start (q := q) (1 - j) = start j
  intro j
  simp only [start, M, LinearMap.add_apply, Module.End.one_apply, PiLp.add_apply, move,
    delta, PiLp.single_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sub_right_comm, sub_self, zero_sub, add_comm]
  simp only [neg_eq_zero, sub_eq_zero, show (1 : ZMod q) = j ↔ j = 1 from eq_comm]

private theorem step_apply_coords (x : E q) (j : ZMod q) :
    step x j = (x j + x (j + 1)) + (x (j - 1) + x j) := by
  simp only [step, M, map_add, move_adjoint, LinearMap.adjoint_one, Module.End.mul_apply,
    LinearMap.add_apply, Module.End.one_apply, PiLp.add_apply]
  simp only [move, LinearMap.coe_mk, AddHom.coe_mk, sub_neg_eq_add, sub_add_cancel]

private theorem mirror_step (x : E q) (hx : x ∈ mirrorSpace q) : step x ∈ mirrorSpace q := by
  change ∀ i, x (1 - i) = x i at hx
  intro j
  rw [step_apply_coords, step_apply_coords, hx j, show 1 - j + 1 = 1 - (j - 1) by ring,
    hx _, ← sub_add_eq_sub_sub, hx _]
  ac_rfl

private theorem mirrored_zeros (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (hh : ρ ≠ 1 / 2)
    (b : ZMod q → Bool) :
    ∃ z : Finset ℕ, (∀ m, m ∈ z ↔
      observe (ratioContrast ρ b) ((step ^ m) start) = 0) ∧ z.card ≤ (q + 1) / 2 - 1 := by
  let f : mirrorSpace q →ₗ[ℝ] mirrorSpace q := step.restrict mirror_step
  let v : mirrorSpace q := ⟨start, mirror_start⟩
  have hf : f.IsSymmetric := fun x y => step_symmetric x.val y.val
  have hp (x : mirrorSpace q) : 0 ≤ ⟪f x, x⟫_ℝ := step_nonneg x.val
  have hk (x : mirrorSpace q) (hx : f x = 0) : ⟪x, v⟫_ℝ = 0 :=
    start_kernel x.val (congrArg Subtype.val hx)
  let L := (observe (ratioContrast ρ b)).comp (mirrorSpace q).subtype
  have hv : L v ≠ 0 := initial_ratio_bias ρ b h0 h1 hh
  obtain ⟨z, hz, hcard⟩ := A397501Spectral.observation_zeros_lt_finrank f hf hp v hk L hv
  have hsize := hcard.trans_le (mirror_rank q)
  refine ⟨z, fun m => (hz m).trans ?_, by omega⟩
  have hi : ((f ^ m) v).val = (step ^ m) start := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ' step, Module.End.mul_apply, Module.End.mul_apply]
                   exact congrArg step ih
  change observe (ratioContrast ρ b) ((f ^ m) v).val = 0 ↔ _
  rw [hi]

/- A ternary coordinate for each pair and one bit for a possible fixed point. -/
private abbrev Pattern (q : ℕ) := (Fin (q / 2) → Fin 3) × (Fin (q % 2) → Bool)

private def trit (a b : Bool) : Fin 3 :=
  if a then (if b then 2 else 1) else (if b then 1 else 0)

private def record (b : ZMod q → Bool) : Pattern q :=
  (fun i => trit (b ((i.val : ZMod q) + 1)) (b (-(i.val : ZMod q))),
   fun _ => b (((q / 2 : ℕ) : ZMod q) + 1))

private theorem trit_contrast (ρ : ℝ) (a b c d : Bool) (h : trit a b = trit c d) :
    ((if a then 1 - ρ else -ρ) + (if b then 1 - ρ else -ρ)) =
    ((if c then 1 - ρ else -ρ) + (if d then 1 - ρ else -ρ)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [trit, add_comm] at *

private theorem reflected_trit {b b' : ZMod q → Bool} (h : record b = record b')
    (j : ZMod q) :
    trit (b j) (b (1 - j)) = trit (b' j) (b' (1 - j)) := by
  have g (i : Fin (q / 2)) :
      trit (b ((i.val : ZMod q) + 1)) (b (-(i.val : ZMod q))) =
      trit (b' ((i.val : ZMod q) + 1)) (b' (-(i.val : ZMod q))) := congrFun (congrArg Prod.fst h) i
  rcases mirror_cover j with ⟨i, rfl | rfl⟩ | ⟨hr, rfl, hfix⟩
  · rw [sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub]
    exact g i
  · have sw (a d : Bool) : trit a d = trit d a := by cases a <;> cases d <;> rfl
    rw [sub_neg_eq_add, add_comm, sw, g, sw]
  · have v : b (((q / 2 : ℕ) : ZMod q) + 1) = b' (((q / 2 : ℕ) : ZMod q) + 1) :=
      congrFun (congrArg Prod.snd h) ⟨0, by omega⟩
    rw [← hfix, v]

private theorem pair_observation (m : ℕ) (f : ZMod q → ℝ) :
    observe (fun j => f j + f (1 - j)) ((step ^ m) start) =
      observe f ((step ^ m) start) + observe f ((step ^ m) start) := by
  let x : E q := (step ^ m) start
  have hx : x ∈ mirrorSpace q := by
    unfold x
    induction m with
    | zero => exact mirror_start
    | succ m ih => rw [pow_succ', Module.End.mul_apply]
                   exact mirror_step _ ih
  have hsym : ∀ j, x (1 - j) = x j := hx
  change (∑ j, (f j + f (1 - j)) * x j) = (∑ j, f j * x j) + ∑ j, f j * x j
  simp only [add_mul, sum_add_distrib]
  have h := Equiv.sum_comp (Equiv.subLeft (1 : ZMod q)) (fun j => f j * x j)
  change (∑ j, f (1 - j) * x (1 - j)) = _ at h
  simp only [hsym] at h
  rw [h]

private theorem record_obs (ρ : ℝ) {b b' : ZMod q → Bool} (h : record b = record b')
    (m : ℕ) :
    observe (ratioContrast ρ b) ((step ^ m) start) =
    observe (ratioContrast ρ b') ((step ^ m) start) := by
  have hp : (fun j => ratioContrast ρ b j + ratioContrast ρ b (1 - j)) =
      (fun j => ratioContrast ρ b' j + ratioContrast ρ b' (1 - j)) :=
    funext (fun j => trit_contrast ρ _ _ _ _ (reflected_trit h j))
  have h0 := pair_observation m (ratioContrast ρ b)
  rw [hp, pair_observation] at h0
  linarith

/- These records can never collect more than half of the total mass. -/
private def sparse (q : ℕ) (s : Fin (q / 2) → Bool) : Pattern q :=
  (fun i => if s i then 1 else 0, fun _ => false)

private theorem sparse_inj (q : ℕ) : Function.Injective (sparse q) := by
  intro s s' h
  funext i
  have e := congrFun (congrArg Prod.fst h) i
  change (if s i then (1 : Fin 3) else 0) = (if s' i then (1 : Fin 3) else 0) at e
  cases hs : s i <;> cases hs' : s' i <;> simp [hs, hs'] at e ⊢

private theorem sparse_no_pair {b : ZMod q → Bool} {s : Fin (q / 2) → Bool}
    (h : record b = sparse q s) (j : ZMod q) : ¬ (b j ∧ b (1 - j)) := by
  have g (i : Fin (q / 2)) :
      trit (b ((i.val : ZMod q) + 1)) (b (-(i.val : ZMod q))) ≠ 2 := by
    have ht := congrFun (congrArg Prod.fst h) i
    change trit (b ((i.val : ZMod q) + 1)) (b (-(i.val : ZMod q))) =
      (if s i then (1 : Fin 3) else 0) at ht
    rw [ht]
    split <;> decide
  rintro ⟨ha, hb⟩
  rcases mirror_cover j with ⟨i, rfl | rfl⟩ | ⟨hr, rfl, _⟩
  · rw [sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub] at hb
    exact g i (by rw [ha, hb]; rfl)
  · rw [sub_neg_eq_add, add_comm] at hb
    exact g i (by rw [ha, hb]; rfl)
  · have v : b (((q / 2 : ℕ) : ZMod q) + 1) = false :=
      congrFun (congrArg Prod.snd h) ⟨0, by omega⟩
    rw [v] at ha
    contradiction

private noncomputable def eligible (q : ℕ) : Finset (Pattern q) :=
  (univ \ (univ.image (sparse q))).erase (record (fun _ : ZMod q => true))

private theorem eligible_card (q : ℕ) [NeZero q] :
    (eligible q).card = 2 ^ (q % 2) * 3 ^ (q / 2) - 2 ^ (q / 2) - 1 := by
  have h : record (fun _ : ZMod q => true) ∈ univ \ univ.image (sparse q) := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hmem
    obtain ⟨s, _, hs⟩ := mem_image.mp hmem
    exact sparse_no_pair hs.symm 0 ⟨rfl, rfl⟩
  rw [eligible, card_erase_of_mem h, card_sdiff_of_subset (subset_univ _),
    card_image_of_injective _ (sparse_inj q)]
  simp [Pattern, mul_comm]

private theorem sparse_observation {b : ZMod q → Bool} {s : Fin (q / 2) → Bool}
    (h : record b = sparse q s) {ρ : ℝ} (hr : 1 / 2 < ρ) (m : ℕ) :
    observe (ratioContrast ρ b) ((step ^ m) start) < 0 := by
  let c := ratioContrast ρ b
  have hc (j : ZMod q) : c j + c (1 - j) ≤ 1 - 2 * ρ := by
    have hn := sparse_no_pair h j
    unfold c ratioContrast
    split_ifs <;> first | linarith | exact (hn ⟨by assumption, by assumption⟩).elim
  have hlt : observe (fun j => c j + c (1 - j)) ((step ^ m) start) < 0 := by
    rw [observation_formula]
    refine lt_of_le_of_lt (sum_le_sum (g := fun j =>
      ((2 * m + 1).choose j : ℝ) * (1 - 2 * ρ)) ?_) ?_
    · exact fun j _ => mul_le_mul_of_nonneg_left (hc _) (by positivity)
    · rw [← sum_mul, row_total]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  rw [pair_observation] at hlt
  change observe c ((step ^ m) start) < 0
  linarith

private theorem eligible_of_zero {ρ : ℝ} (hr : 1 / 2 < ρ) (h1 : ρ < 1)
    {m : ℕ} {b : ZMod q → Bool} (h : observe (ratioContrast ρ b) ((step ^ m) start) = 0) :
    record b ∈ eligible q := by
  refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
  · intro he
    rw [record_obs ρ he, observation_formula] at h
    simp only [ratioContrast, ite_true, ← sum_mul, row_total] at h
    exact (mul_pos (show (0 : ℝ) < 2 ^ (2 * m + 1) by positivity) (sub_pos.mpr h1)).ne' h
  · intro hmem
    obtain ⟨s, _, hs⟩ := mem_image.mp hmem
    exact (sparse_observation hs.symm hr m).ne h

private theorem complement_observation (ρ : ℝ) (b : ZMod q → Bool) (m : ℕ) :
    observe (ratioContrast (1 - ρ) (fun j => !(b j))) ((step ^ m) start) =
      -observe (ratioContrast ρ b) ((step ^ m) start) := by
  have hc : ratioContrast (1 - ρ) (fun j => !(b j)) = fun j => -ratioContrast ρ b j := by
    funext j
    cases h : b j <;> simp [ratioContrast, h]
  rw [hc, observation_formula, observation_formula]
  simp only [mul_neg, sum_neg_distrib]

private theorem count_hits (q : ℕ) [NeZero q] (ρ : ℝ) (hr : 1 / 2 < ρ) (h1 : ρ < 1)
    (z : Finset ℕ) (hz : ∀ m ∈ z, ∃ b : ZMod q → Bool,
      observe (ratioContrast ρ b) ((step ^ m) start) = 0) :
    z.card ≤ (2 ^ (q % 2) * 3 ^ (q / 2) - 2 ^ (q / 2) - 1) * ((q + 1) / 2 - 1) := by
  classical
  have hm := mirrored_zeros (q := q) ρ (by linarith) h1 hr.ne'
  choose roots mem_roots bound_roots using hm
  let decode : Pattern q → (ZMod q → Bool) := Function.invFun record
  let f := roots ∘ decode
  have hs : z ⊆ (eligible q).biUnion f := by
    intro m h
    obtain ⟨b, hb⟩ := hz m h
    have e : record (decode (record b)) = record b := Function.invFun_eq ⟨b, rfl⟩
    refine mem_biUnion.mpr ⟨record b, eligible_of_zero hr h1 hb, ?_⟩
    exact (mem_roots _ m).mpr ((record_obs ρ e m).trans hb)
  rw [← eligible_card q]
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ (fun c _ => bound_roots (decode c)))

/-- Reflect around the middle of the row and discard all one-sided
selection patterns that cannot realize the larger complementary ratio. -/
theorem reflected_ratio_rows_card_le (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hh : ρ ≠ 1 / 2) :
    ∃ z : Finset ℕ,
      (∀ m, m ∈ z ↔ ∃ b : ZMod q → Bool, residueWeight m b = ρ * 2 ^ (2 * m + 1)) ∧
      z.card ≤ (2 ^ (q % 2) * 3 ^ (q / 2) - 2 ^ (q / 2) - 1) * ((q + 1) / 2 - 1) := by
  obtain ⟨z, hz, _⟩ := finite_ratio_rows_card_le (q := q) ρ h0 h1 hh
  have hhit (m : ℕ) (hm : m ∈ z) : ∃ b : ZMod q → Bool,
      observe (ratioContrast ρ b) ((step ^ m) start) = 0 := by
    obtain ⟨b, hb⟩ := (hz m).mp hm
    exact ⟨_, (ratio_observation ρ b m).trans (sub_eq_zero.mpr hb)⟩
  refine ⟨z, hz, ?_⟩
  rcases lt_or_gt_of_ne hh with h | h
  · apply count_hits q (1 - ρ) (by linarith) (by linarith)
    intro m hm
    obtain ⟨b, hb⟩ := hhit m hm
    exact ⟨_, (complement_observation ρ b m).trans (by rw [hb, neg_zero])⟩
  · exact count_hits q ρ h h1 z hhit

/-- Quantitative version of the fixed-period exclusion for quarter-weight blocks. -/
theorem reflected_quarter_rows_card_le :
    ∃ z : Finset ℕ,
      (∀ m, m ∈ z ↔ ∃ b : ZMod q → Bool,
        (∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
          4 * (2 * m + 1).choose j) = 2 ^ (2 * m + 1)) ∧
      z.card ≤ (2 ^ (q % 2) * 3 ^ (q / 2) - 2 ^ (q / 2) - 1) * ((q + 1) / 2 - 1) := by
  obtain ⟨z, hm, hz⟩ := reflected_ratio_rows_card_le (q := q) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, fun m ↦ (hm m).trans ?_, hz⟩
  apply exists_congr
  intro b
  have he :
      ((∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
        4 * (2 * m + 1).choose j : ℕ) : ℝ) = 4 * residueWeight m b := by
    push_cast
    rw [residueWeight, mul_sum]
  have ht : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 1) := by push_cast; rfl
  constructor
  · intro h
    have hcast : ((∑ j ∈ (range (2 * m + 2)).filter (fun j : ℕ ↦ b (j : ZMod q)),
        4 * (2 * m + 1).choose j : ℕ) : ℝ) = ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
      rw [he, ht, h]
      ring
    exact_mod_cast hcast
  · intro h
    have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) h
    rw [he, ht] at hc
    linarith

end A397501Periodic
