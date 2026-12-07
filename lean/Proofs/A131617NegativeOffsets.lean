import Proofs.A131617MovingDigits
import Mathlib.Tactic.Linarith

/-! Decimal blocks in powers whose exponents precede a multiple of a power of ten. -/
namespace A131617NegativeOffsets

/-- Width of a suffix whose leading digits can be prescribed at offset `a + 4`. -/
def width (a t : ℕ) : ℕ := (9*t + 5) * 3^a

private theorem width_ge (a t : ℕ) : 5 ≤ width a t := by
  have hb : 0 < (3 : ℕ)^a := by positivity
  unfold width
  nlinarith

private theorem linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1 + n*x + x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨n+z+x*z, by rw [pow_succ, hz]; ring⟩

private theorem lift_ten (a : ℕ) :
    ∃ z : ℕ, 10^(3^a) = 1 + 9*3^a*(1+9*z) := by
  induction a with
  | zero => exact ⟨0, rfl⟩
  | succ a ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + 3^a*(1+9*z)^2 + 3*(3^a)^2*(1+9*z)^3, ?_⟩
    rw [pow_succ 3 a, pow_mul, hz]
    ring

private theorem decimal_expansion (a t : ℕ) :
    ∃ c : ℕ, 10^(width a t) = 1 + 45*3^a + 81*3^a*c := by
  obtain ⟨z, hz⟩ := lift_ten a
  obtain ⟨v, hv⟩ := linear (9*3^a*(1+9*z)) (9*t+5)
  refine ⟨t + (9*t+5)*z + 3^a*(1+9*z)^2*v, ?_⟩
  rw [width, Nat.mul_comm (9*t+5), pow_mul, hz, hv]
  ring

private theorem period (s e : ℕ) (hs : 4 ≤ s) (h : 500*10^(s-4) ∣ e) :
    3^e ≡ 1 [MOD 10^s] := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j+4 := ⟨s-4, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨v, rfl⟩ := h
  obtain ⟨z, hz⟩ := A131617MovingBlock.power_form j 5
  have hb : 3^(500*10^j) = 1 + 10^(j+4)*(261+100*z) := by
    rw [show 500*10^j = 100*10^j*5 by ring, hz, pow_add]
    ring
  have he : 3^(500*10^j) ≡ 1 [MOD 10^(j+4)] := by
    rw [hb, Nat.add_modulus_mul_modEq_iff]
  simpa only [pow_mul, one_pow] using he.pow v

/-- An exact formula for the least residue of the inverse of `3^(a+4)`,
transferred to every power with the indicated exponent congruence. -/
theorem suffix_identity (a t k : ℕ)
    (h : 500*10^(width a t-4) ∣ k+(a+4)) :
    3^(a+4) * (3^k % 10^(width a t)) =
      1 + (45*3^a-1)*10^(width a t) := by
  let b := 3^a
  let W := 10^(width a t)
  have hb : 0 < b := by dsimp [b]; positivity
  have hW : 1 < W := one_lt_pow₀ (by decide) (by have := width_ge a t; omega)
  have hA : 45*b-1+1 = 45*b := by omega
  have hq : 3^(a+4) = 81*b := by dsimp [b]; rw [pow_add]; ring
  obtain ⟨c, hc⟩ := decimal_expansion a t
  change W = 1 + 45*b + 81*b*c at hc
  let y := 25*b + (45*b-1)*c
  have hy : (81*b)*y = 1 + (45*b-1)*W := by
    rw [hc]
    dsimp [y]
    nlinarith only [hA, congrArg (fun n => n * (45*b)) hA]
  have hyW : y < W := by
    have ht : (81*b)*y < (81*b)*W := calc
      _ = 1 + (45*b-1)*W := hy
      _ < W + (45*b-1)*W := Nat.add_lt_add_right hW _
      _ = (45*b-1+1)*W := by ring
      _ ≤ (81*b)*W := Nat.mul_le_mul_right _ (by omega)
    exact lt_of_mul_lt_mul_left' ht
  have hn : 3^(a+4)*3^k ≡ 1 [MOD W] := by
    rw [← pow_add, Nat.add_comm (a+4)]
    exact period _ _ (by have := width_ge a t; omega) h
  have hi : 3^(a+4)*y ≡ 1 [MOD W] := by
    rw [hq, hy, Nat.add_mul_modulus_modEq_iff]
  have hcop : Nat.Coprime W (3^(a+4)) :=
    (((by decide : Nat.Coprime 10 3).pow_left _).pow_right _)
  have hr := Nat.ModEq.cancel_left_of_coprime hcop (hn.trans hi.symm)
  change 3^k % W = y % W at hr
  rw [Nat.mod_eq_of_lt hyW] at hr
  change 3^(a+4)*(3^k%W) = 1+(45*b-1)*W
  rw [hr, hq, hy]

/-- The natural number written as `w` copies of the digit five. -/
def fives : ℕ → ℕ
  | 0 => 0
  | w+1 => 10*fives w + 5

private theorem fives_spec (w : ℕ) : 9*fives w + 5 = 5*10^w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [fives, pow_succ]; omega

/-- The leading `w` places in the specified suffix are all fives. -/
theorem suffix_block (a t k w : ℕ) (hw : w ≤ width a t)
    (hsize : 10^w ≤ 45*3^a) (h : 500*10^(width a t-4) ∣ k+(a+4)) :
    (3^k % 10^(width a t)) / 10^(width a t-w) = fives w := by
  let b := 3^a
  let H := 10^(width a t-w)
  let T := 10^w
  let y := 3^k % 10^(width a t)
  have hb : 0 < b := by dsimp [b]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hq : 0 < 81*b := by omega
  have hsplit : 10^(width a t) = H*T := by
    dsimp [H,T]; rw [← pow_add, Nat.sub_add_cancel hw]
  have he := suffix_identity a t k h
  change 3^(a+4)*y = 1 + (45*b-1)*10^(width a t) at he
  rw [show 3^(a+4) = 81*b by dsimp [b]; rw [pow_add]; ring, hsplit] at he
  have hA : 45*b-1+1 = 45*b := by omega
  have hF := fives_spec w
  change 9*fives w + 5 = 5*T at hF
  have balance : 81*b*y + T*H = 81*b*(fives w*H) + 45*b*H + 1 := by
    calc
      _ = 1 + (45*b-1+1)*(H*T) := by rw [he]; ring
      _ = 1 + (9*b*H)*(5*T) := by rw [hA]; ring
      _ = _ := by rw [← hF]; ring
  change y/H = fives w
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left (c := 81*b) _ hq
    have bound := Nat.mul_le_mul_right H hsize
    change T*H ≤ 45*b*H at bound
    omega
  · apply lt_of_mul_lt_mul_left' (a := 81*b)
    have pos := Nat.mul_pos hb hH
    nlinarith only [balance, pos, Nat.zero_le (T*H)]

end A131617NegativeOffsets
