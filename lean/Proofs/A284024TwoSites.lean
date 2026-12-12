import Mathlib

/-!
The Rule 782 cell definition and the lemmas through safeAxis are from
lefttosolve2/open-math-agents (Apache-2.0).
* @clementtrecourt, statements/oeis-a284024.lean,
  blob 8024ded0bc5211126ff1a2baf6cbb1d0ad63b447.
* @adammcarter, reductions/oeis-a284024.R1.lean,
  blob 217cc0d32a569944d9ec6f302bb86b218adddb15, building on @qu1r0ra
  and @thehalvo. The target H2 is from reductions/oeis-a284024.R1.H2.R1.lean,
  blob a5d6da7ac08716fa0eda8e073f1a16daf84ee001.
-/

namespace OMA.S_oeis_a284024

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

end OMA.S_oeis_a284024

namespace OMA.R_oeis_a284024_R1
open OMA.S_oeis_a284024 (cell)

namespace Rule782
open OMA.S_oeis_a284024 (cell)

private def SafeAxis : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 0 0 = true ∧ cell 782 t 2 0 = false

private def Clock : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 1 0 = decide (t % 4 = 1 ∨ t % 4 = 2)

section

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to `t = 22`

`gridRow t y` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON after `t` steps. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 1, 0 => 3 | 2, 0 => 7 | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4 | 5, 0 => 59 | 5, 1 => 20 | 6, 0 => 127
  | 6, 1 => 22 | 6, 2 => 16 | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56
  | 7, 3 => 16 | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24 | 10, 0 => 2029
  | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16 | 11, 0 => 3429 | 11, 1 => 1112
  | 11, 2 => 936 | 11, 3 => 272 | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696
  | 12, 3 => 280 | 12, 4 => 256 | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656
  | 13, 3 => 264 | 13, 4 => 896 | 13, 5 => 256 | 14, 0 => 32665 | 14, 1 => 6116
  | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984 | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256 | 16, 0 => 103967 | 16, 1 => 18854
  | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336 | 16, 5 => 1120 | 16, 6 => 704
  | 16, 7 => 384 | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048
  | 17, 4 => 2336 | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384 | 18, 0 => 518935
  | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144 | 18, 5 => 1408
  | 18, 6 => 576 | 18, 7 => 256 | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728
  | 19, 3 => 71464 | 19, 4 => 2624 | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256 | 21, 0 => 3899667 | 21, 1 => 1402812
  | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464 | 21, 5 => 66176 | 21, 6 => 576
  | 21, 7 => 256 | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656
  | 22, 4 => 508992 | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0 :
    ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
      stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1 :
    ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2 :
    ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3 :
    ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
  decide

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  have hi : i < 23 := by omega
  have hj : j < 12 := by omega
  by_cases h0 : t < 8
  · exact gridStep0 ⟨t, h0⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h1 : t < 15
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    exact gridStep1 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h2 : t < 19
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
    exact gridStep2 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
  exact gridStep3 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji

lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

/-! ### The edge band, for `t ≥ 22`

Bit `e` of `bandRow r y` is the cell `(t + 1 - e - y, y)` for any `t ≥ 22` with `t % 8 = r`
(`e + 2y ≤ 16`). `tv r y k` reads it at `k = e + 2`, and is OFF for `k < 2` (outside the
diamond). -/

private def bandRow : ℕ → ℕ → ℕ
  | 0, 0 => 422 | 0, 1 => 11044 | 0, 2 => 6804 | 0, 3 => 444 | 0, 4 => 292
  | 0, 5 => 68 | 0, 6 => 20 | 0, 7 => 4 | 1, 0 => 1006 | 1, 1 => 21578
  | 1, 2 => 5896 | 1, 3 => 472 | 1, 4 => 72 | 1, 5 => 40 | 1, 6 => 8
  | 2, 0 => 3454 | 2, 1 => 10900 | 2, 2 => 3090 | 2, 3 => 400 | 2, 4 => 16
  | 2, 5 => 80 | 2, 6 => 16 | 3, 0 => 4310 | 3, 1 => 21922 | 3, 2 => 4270
  | 3, 3 => 930 | 3, 4 => 160 | 3, 5 => 32 | 4, 0 => 8486 | 4, 1 => 10692
  | 4, 2 => 2516 | 4, 3 => 1476 | 4, 4 => 450 | 4, 5 => 64 | 5, 0 => 16622
  | 5, 1 => 31146 | 5, 2 => 4392 | 5, 3 => 264 | 5, 4 => 270 | 5, 5 => 2
  | 6, 0 => 510 | 6, 1 => 23540 | 6, 2 => 2674 | 6, 3 => 528 | 6, 4 => 62
  | 6, 5 => 4 | 6, 6 => 2 | 7, 0 => 470 | 7, 1 => 5570 | 7, 2 => 7246
  | 7, 3 => 1162 | 7, 4 => 214 | 7, 5 => 34 | 7, 6 => 14 | 7, 7 => 2
  | _, _ => 0

private def tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
    rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
      (tv r.val (y.val + 1) e.val)
      (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
    tv ((r.val + 1) % 8) y.val (e.val + 2) := by
  decide

lemma tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
  decide

/-- The band at time `t`, read in the frame moving with the front. -/
private def Inv (t : ℕ) : Prop :=
  ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
    cell 782 t x j = tv (t % 8) y k

/-- The axis between the core and the band is OFF. -/
private def Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

lemma inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
    (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
  cell_outside t x j (by subst hj; omega)

lemma inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
    simp [tv, hk]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  subst hj
  rw [cell_succ]
  have h1 := ih x y y (e + 1) rfl (by omega) (by omega)
  have h2 := ih (x + 1) y y e rfl (by omega) (by omega)
  have h3 := ih (x - 1) y y (e + 2) rfl (by omega) (by omega)
  have h4 := ih x ((y : ℤ) + 1) (y + 1) e (by omega) (by omega) (by omega)
  have h5 : cell 782 t x ((y : ℤ) - 1) =
      (if y = 0 then tv (t % 8) 1 e else tv (t % 8) (y - 1) (e + 2)) := by
    split_ifs with hy0
    · subst hy0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, cell_neg_j]
      exact ih x 1 1 e (by norm_num) (by omega) (by omega)
    · exact ih x ((y : ℤ) - 1) (y - 1) (e + 2) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]
  exact bandCert ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ ⟨e, by omega⟩ hb

lemma mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
    Mid (t + 1) := by
  intro x hx3 hxt
  rw [cell_succ]
  have hr := tvEdge ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
  have c1 : cell 782 t (x : ℤ) 0 = false := by
    by_cases h : x + 17 ≤ t + 1
    · exact hM x hx3 h
    · rw [hI (x : ℤ) 0 0 18 (by simp) (by omega) (by omega)]
      exact hr.2
  have c2 : cell 782 t ((x : ℤ) + 1) 0 = false := by
    by_cases h : x + 1 + 17 ≤ t + 1
    · have := hM (x + 1) (by omega) h
      push_cast at this
      exact this
    · rcases (show t + 2 - x = 17 ∨ t + 2 - x = 18 by omega) with h' | h'
      · rw [hI ((x : ℤ) + 1) 0 0 17 (by simp) (by omega) (by omega)]
        exact hr.1
      · rw [hI ((x : ℤ) + 1) 0 0 18 (by simp) (by omega) (by omega)]
        exact hr.2
  have c3 : cell 782 t ((x : ℤ) - 1) 0 = false := by
    by_cases h : x = 3
    · subst h
      rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
      exact h2
    · have := hM (x - 1) (by omega) (by omega)
      rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
  rw [c1, c2, c3, show (0 : ℤ) - 1 = -(0 + 1) by norm_num, cell_neg_j]
  cases cell 782 t (x : ℤ) (0 + 1) <;> rfl

lemma inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
    gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
  decide

lemma inv_base : Inv 22 := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
    simp [tv, hk]
  · subst hj
    rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
    exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

lemma mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
  decide

lemma mid_base : Mid 22 := by
  intro x h3 h
  rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
  exact mid_base_fin ⟨x, by omega⟩ h3

lemma good (h1 : SafeAxis) (t : ℕ) (ht : 22 ≤ t) : Inv t ∧ Mid t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨inv_base, mid_base⟩
  | succ t ht ih => exact ⟨inv_step t ht ih.1, mid_step t ih.1 ih.2 (h1 t ht).2⟩

end
namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
origin and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

private def advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 p.c32 p.c21 p.c32 p.c21,
     update p.c31 c41 p.c21 p.c32 false, p.c32,
     update p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     update p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1, paired t 3 2 (by omega), evolve t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The certificate
checks every exterior input and every transition, including the return from
odd to even time. -/
private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (code p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate :
    ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

theorem certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
  cases p
  exact certificate _ _ _ _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (oddTime t) (readPatch t) ih.1
    have flip : oddTime (t + 1) = !(oddTime t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [oddTime, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [oddTime, h, hn]
    refine ⟨?_, middle_next t ht ih.2 hc.1⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

theorem safeAxis : SafeAxis := by
  intro t ht
  exact ⟨Rule782Core.origin t,
    (Rule782Core.certified _ _ (Rule782Core.invariant t ht).1).1⟩


end Rule782
end OMA.R_oeis_a284024_R1

namespace OMA.R_oeis_a284024_R1_H2_R1
open OMA.S_oeis_a284024 (cell)

/-- The nearby site (4,1) is on at that same phase. -/
def H2 : Prop := ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 4 1 = true

end OMA.R_oeis_a284024_R1_H2_R1

/-!
# Two sites on the seventh diagonal for the Rule 782 axis

The pair (4,3), (5,2) can change state. Only a simultaneous loss of both
can disrupt the (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false))riangle. Two explicit patterns characterize its
first loss and force (3,2) on four generations after the pattern.
The two exclusions below together are equivalent to darkness at (3,2)
at all odd times from 25, and imply the requested assertion about (4,1).

Source of the checkerboard and the finite grid: @adammcarter, @qu1r0ra
and @thehalvo in the imported reductions. The four-site argument and
the finite expansion technique in PR 260176 (@treybeathard-jpg)
motivated this analysis. Here (4,3) need not stay on.
-/
namespace OMA.R_oeis_a284024_R1_H2_R1_H2_R1

open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R1.Rule782

/-- Exclude six lit sites on two consecutive odd diagonals. -/
def H1 : Prop := ∀ t : ℕ, 25 ≤ t → t % 2 = 1 →
  ¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
     cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
     cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true)

/-- The alternate obstruction needs the stored bit at (4,4). -/
def H2 : Prop := ∀ t : ℕ, 25 ≤ t → t % 2 = 1 →
  ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
     cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
     cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)

lemma expand (t u : ℕ) (h : u = t + 1) (x y : ℤ) :
    cell 782 u x y = (782 : ℕ).testBit ((cell 782 t x y).toNat + 2 *
      ((cell 782 t (x+1) y).toNat + (cell 782 t (x-1) y).toNat +
       (cell 782 t x (y+1)).toNat + (cell 782 t x (y-1)).toNat)) := by
  subst u
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma initial : (cell 782 25 2 1 = true ∧ cell 782 25 3 2 = false ∧ cell 782 25 4 1 = true ∧
       (cell 782 25 4 3 = true ∨ cell 782 25 3 3 = false)) ∧
    (cell 782 25 4 3 = true ∨ cell 782 25 5 2 = true) := by
  have init : cell 782 25 2 1 = true ∧ cell 782 25 3 2 = false ∧
      cell 782 25 4 1 = true ∧ cell 782 25 4 3 = true := by
    simp only [expand 24 25 rfl, expand 23 24 rfl, expand 22 23 rfl,
      cell_eq_gridVal 22 le_rfl]
    decide
  obtain ⟨a, b, c, d⟩ := init
  exact ⟨⟨a, b, c, Or.inl d⟩, Or.inl d⟩

lemma triangle (t : ℕ) (ht : 25 ≤ t)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false))) :
    cell 782 (t+1) 2 2 = false ∧ cell 782 (t+1) 3 1 = false ∧
    cell 782 (t+1) 3 3 = false ∧
    (cell 782 (t+1) 4 2 = false ↔ (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) := by
  obtain ⟨a,b,c,k⟩ := hi
  have z : cell 782 t 3 0 = false :=
    (good safeAxis t (by omega)).2 3 (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expand t _ rfl]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 2 1, b, a]
    cases cell 782 t 2 2 <;> rfl
  · rw [expand t _ rfl]
    norm_num only
    rw [c, a, b, z]
    cases cell 782 t 3 1 <;> rfl
  · rw [expand t _ rfl]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, b]
    rcases k with d | k
    · rw [d]
      cases cell 782 t 3 3 <;> rfl
    · rw [k]
      cases cell 782 t 4 3 <;> rfl
  · rw [expand t _ rfl]
    norm_num only
    rw [b, c]
    cases cell 782 t 4 3 <;> cases cell 782 t 5 2 <;> cases cell 782 t 4 2 <;> decide

lemma detector (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false))) :
    cell 782 (t+2) 3 2 = false ↔ (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) := by
  obtain ⟨p,q,r,s⟩ := triangle t ht hi
  rw [expand (t+1) _ rfl]
  norm_num only
  rw [Rule782Core.paired t 3 2 (by omega), hi.2.1, p, q, r, ← s]
  cases cell 782 (t+1) 4 2 <;> decide

lemma inner_next (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)))
    (hp : (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) :
    (cell 782 (t+2) 2 1 = true ∧ cell 782 (t+2) 3 2 = false ∧ cell 782 (t+2) 4 1 = true ∧
       (cell 782 (t+2) 4 3 = true ∨ cell 782 (t+2) 3 3 = false)) := by
  obtain ⟨p,q,r,s⟩ := triangle t ht hi
  have a := (safeAxis (t+1) (by omega)).2
  have c : cell 782 (t+1) 4 0 = false :=
    (good safeAxis (t+1) (by omega)).2 4 (by decide) (by omega)
  refine ⟨?_, (detector t ht ho hi).2 hp, ?_, Or.inr ?_⟩
  · rw [expand (t+1) _ rfl]
    norm_num only
    rw [Rule782Core.paired t 2 1 (by omega), hi.1, q, p, a]
    cases cell 782 (t+1) 1 1 <;> rfl
  · rw [expand (t+1) _ rfl]
    norm_num only
    rw [Rule782Core.paired t 4 1 (by omega), hi.2.2.1, q, s.mpr hp, c]
    cases cell 782 (t+1) 5 1 <;> rfl
  · exact (Rule782Core.paired (t+1) 3 3 (by omega)).trans r

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
/-- The only two ways to lose the pair. The terms a,b,c are respectively the
next states at (4,4), (5,3), (6,2). The bit l at (5,1) is forced off when e is on. -/
lemma pair_table : ∀ d e f h g j m n o l : Bool,
    (d = true ∨ e = true) → (e = true → l = false) →
    let tick := fun (c e w n s : Bool) =>
      (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    let a := tick m f d f d
    let b := tick n h d f e
    let c := tick o j e h g
    (tick d b false a false = true ∨ tick e c false b l = true) ↔
      ¬ (d = true ∧ e = true ∧ f = true ∧ h = true ∧ g = true ∧ j = true) ∧
      ¬ (d = false ∧ e = true ∧ m = true ∧ f = false ∧ h = false ∧
         g = false ∧ j = false) := by
  decide

lemma pair_next (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)))
    (hp : (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) :
    (cell 782 (t+2) 4 3 = true ∨ cell 782 (t+2) 5 2 = true) ↔
       (¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
          cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
          cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true) ∧
       ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
          cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
          cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)) := by
  have hl : cell 782 t 5 2 = true → cell 782 (t+1) 5 1 = false := by
    intro e
    have z : cell 782 t 5 0 = false :=
      (good safeAxis t (by omega)).2 5 (by decide) (by omega)
    rw [expand t _ rfl]
    norm_num only
    rw [hi.2.2.1, e, z]
    cases cell 782 t 5 1 <;> cases cell 782 t 6 1 <;> rfl
  obtain ⟨_,_,r,s⟩ := triangle t ht hi
  rw [expand (t+1) _ rfl 4 3, expand (t+1) _ rfl 5 2]
  norm_num only
  rw [Rule782Core.paired t 4 3 (by omega), Rule782Core.paired t 5 2 (by omega),
    r, s.mpr hp, expand t _ rfl 4 4, expand t _ rfl 5 3, expand t _ rfl 6 2]
  norm_num only
  rw [cell_swap t 5 4, cell_swap t 4 3]
  exact pair_table _ _ _ _ _ _ _ _ _ _ hp hl

/-- In a protected triangle, failure has an observable four-step delay. -/
theorem delay (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1)
    (hi : (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)))
    (hp : (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true)) :
    cell 782 (t+4) 3 2 = false ↔
       (¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
          cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
          cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true) ∧
       ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
          cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
          cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)) := by
  exact (detector (t+2) (by omega) (by omega) (inner_next t ht ho hi hp)).trans
    (pair_next t ht ho hi hp)

lemma orbit (ok : ∀ t : ℕ, 25 ≤ t → t % 2 = 1 →
       (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)) →
       (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) →
       (¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧
          cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧
          cell 782 t 6 1 = true ∧ cell 782 t 7 2 = true) ∧
       ¬ (cell 782 t 4 3 = false ∧ cell 782 t 5 2 = true ∧ cell 782 t 4 4 = true ∧
          cell 782 t 5 4 = false ∧ cell 782 t 6 3 = false ∧
          cell 782 t 6 1 = false ∧ cell 782 t 7 2 = false)))
    (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1) :
    (cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧
       (cell 782 t 4 3 = true ∨ cell 782 t 3 3 = false)) ∧
    (cell 782 t 4 3 = true ∨ cell 782 t 5 2 = true) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 25 + 2*k := ⟨(t-25)/2, by omega⟩
  clear ht ho
  induction k with
  | zero => exact initial
  | succ k ih =>
    rw [show 25 + 2*(k+1) = 25 + 2*k + 2 by omega]
    exact ⟨inner_next _ (by omega) (by omega) ih.1 ih.2,
      (pair_next _ (by omega) (by omega) ih.1 ih.2).mpr
        (ok _ (by omega) (by omega) ih.1 ih.2)⟩

theorem dark_iff :
    (∀ t : ℕ, 25 ≤ t → t % 2 = 1 → cell 782 t 3 2 = false) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have step := fun t ht ho hi hp =>
      (delay t ht ho hi hp).mp (h (t+4) (by omega) (by omega))
    have goodAt := fun t ht ho => (orbit step t ht ho).elim (step t ht ho)
    exact ⟨fun t ht ho => (goodAt t ht ho).1, fun t ht ho => (goodAt t ht ho).2⟩
  · rintro ⟨a,b⟩ t ht ho
    exact (orbit (fun u hu p _ _ => ⟨a u hu p, b u hu p⟩) t ht ho).1.2.1

/-- Darkness at all odd times on (3,2) forces (4,1) on at all those times. -/
theorem light_of_dark
    (h : ∀ t : ℕ, 25 ≤ t → t % 2 = 1 → cell 782 t 3 2 = false)
    (t : ℕ) (ht : 25 ≤ t) (ho : t % 2 = 1) : cell 782 t 4 1 = true := by
  obtain ⟨a,b⟩ := dark_iff.mp h
  exact (orbit (fun u hu p _ _ => ⟨a u hu p, b u hu p⟩) t ht ho).1.2.2.1

theorem main : H1 → H2 → OMA.R_oeis_a284024_R1_H2_R1.H2 := by
  intro a b t ht ho
  exact light_of_dark (dark_iff.mpr ⟨a,b⟩) t (by omega) (by omega)

end OMA.R_oeis_a284024_R1_H2_R1_H2_R1
