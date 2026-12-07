import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Critical bridges in two-terminal reliability. `accepted` and `openTotal` are
exhaustive specification counts. The concrete strip is counted independently by
`scripts/bridge_certificate.cpp`. The arithmetic below uses no native oracle. -/
namespace BridgeCubeRoot
open Filter Topology

def Outcome : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Outcome n

def mean : (n : ℕ) → ℝ → (Outcome n → ℝ) → ℝ
  | 0, _, g => g ()
  | n + 1, p, g => (1-p) * mean n p (fun x => g (false,x)) + p * mean n p (fun x => g (true,x))

def bit (b : Bool) : ℝ := if b then 1 else 0

def reliability (n : ℕ) (f : Outcome n → Bool) (p : ℝ) : ℝ := mean n p (fun x => bit (f x))

def increasing : (n : ℕ) → (Outcome n → Bool) → Prop
  | 0, _ => True
  | n+1, f => increasing n (fun x => f (false,x)) ∧ increasing n (fun x => f (true,x)) ∧
      ∀ x, f (false,x) = true → f (true,x) = true

/-- Sum of indicators of open coordinates whose deletion changes acceptance to rejection. -/
def openPivots : (n : ℕ) → (Outcome n → Bool) → Outcome n → ℝ
  | 0, _, _ => 0
  | n+1, f, (false,x) => openPivots n (fun z => f (false,z)) x
  | n+1, f, (true,x) => openPivots n (fun z => f (true,z)) x + bit (f (true,x) && !(f (false,x)))

noncomputable def bridges (n : ℕ) (f : Outcome n → Bool) : ℝ := mean n (1/2) (openPivots n f)

private theorem mean_add (n) (p : ℝ) (g h : Outcome n → ℝ) :
    mean n p (fun x => g x + h x) = mean n p g + mean n p h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mean]; rw [ih, ih]; ring

private theorem mean_sub (n) (p : ℝ) (g h : Outcome n → ℝ) :
    mean n p (fun x => g x - h x) = mean n p g - mean n p h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mean]; rw [ih, ih]; ring

private theorem pivotal_bit (a b : Bool) (h : a = true → b = true) :
    bit (b && !a) = bit b - bit a := by cases a <;> cases b <;> simp_all [bit]

/-- The fair-edge Russo identity for every increasing event, counting only open pivots. -/
theorem half_russo (n) (f : Outcome n → Bool) (h : increasing n f) :
    HasDerivAt (reliability n f) (2 * bridges n f) (1/2) := by
  induction n with
  | zero =>
    change HasDerivAt (fun _ : ℝ => bit (f ())) (2*0) (1/2)
    rw [mul_zero]; exact hasDerivAt_const _ _
  | succ n ih =>
    let lo : Outcome n → Bool := fun x => f (false,x)
    let hi : Outcome n → Bool := fun x => f (true,x)
    have hd₀ := ih lo h.1
    have hd₁ := ih hi h.2.1
    have hd := (((hasDerivAt_const (1/2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id _)).mul hd₀).add
      ((hasDerivAt_id _).mul hd₁)
    have e : bridges (n+1) f = (1-1/2) * bridges n lo + (1/2) *
        (bridges n hi + (reliability n hi (1/2) - reliability n lo (1/2))) := by
      change _ * _ + _ * mean n _ (fun x => openPivots n hi x + bit (hi x && !(lo x))) = _
      simp_rw [pivotal_bit (lo _) (hi _) (h.2.2 _)]
      rw [mean_add, mean_sub]; rfl
    apply hd.congr_deriv
    rw [e]; dsimp; ring

/-- Exhaustive connected-configuration count and sum of the number of open edges. -/
def accepted : (n : ℕ) → (Outcome n → Bool) → ℕ
  | 0, f => if f () then 1 else 0
  | n+1, f => accepted n (fun x => f (false,x)) + accepted n (fun x => f (true,x))

def openTotal : (n : ℕ) → (Outcome n → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => openTotal n (fun x => f (false,x)) + openTotal n (fun x => f (true,x)) +
      accepted n (fun x => f (true,x))

theorem half_count (n) (f : Outcome n → Bool) :
    reliability n f (1/2) = (accepted n f : ℝ) / 2^n := by
  induction n with
  | zero => cases h : f () <;> simp [reliability, mean, accepted, bit, h]
  | succ n ih =>
    change (1-1/2) * reliability n _ _ + (1/2) * reliability n _ _ = _
    rw [ih, ih]; simp only [accepted, Nat.cast_add, pow_succ]; ring

theorem derivative_count (n) (f : Outcome n → Bool) : HasDerivAt (reliability n f)
    ((4 * (openTotal n f : ℝ) - 2 * n * (accepted n f : ℝ)) / 2^n) (1/2) := by
  induction n with
  | zero =>
    change HasDerivAt (fun _ : ℝ => bit (f ())) _ _
    simpa [openTotal] using (hasDerivAt_const (1/2 : ℝ) (bit (f ())))
  | succ n ih =>
    have hd := (((hasDerivAt_const (1/2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id _)).mul
      (ih (fun x => f (false,x)))).add ((hasDerivAt_id _).mul (ih (fun x => f (true,x))))
    apply hd.congr_deriv
    simp only [Pi.sub_apply, id_eq, half_count, openTotal, accepted, Nat.cast_add, Nat.cast_succ, pow_succ]
    ring

/-- The first `k` physical edge choices of a block and the unused suffix. -/
def split (r : ℕ) : (k : ℕ) → Outcome (r+k) → Outcome k × Outcome r
  | 0, x => ((),x)
  | k+1, (b,x) => let (y,z) := split r k x; ((b,y),z)

private theorem mean_split (r k) (p : ℝ) (h : Outcome k → Outcome r → ℝ) :
    mean (r+k) p (fun x => h (split r k x).1 (split r k x).2) =
      mean k p (fun y => mean r p (h y)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (1-p) * mean (r+k) p (fun x => h (false,(split r k x).1) (split r k x).2) +
      p * mean (r+k) p (fun x => h (true,(split r k x).1) (split r k x).2) = _
    rw [ih (fun y z => h (false,y) z), ih (fun y z => h (true,y) z)]; rfl

private theorem mean_choice (n) (p : ℝ) (f : Outcome n → Bool) (a b : ℝ) :
    mean n p (fun x => if f x then b else a) = (1-reliability n f p)*a + reliability n f p*b := by
  induction n with
  | zero => cases h : f () <;> simp [reliability, mean, bit, h]
  | succ n ih =>
    change (1-p)*mean n p (fun x => if f (false,x) then b else a) +
      p*mean n p (fun x => if f (true,x) then b else a) = _
    rw [ih, ih]; simp only [reliability, mean]; ring

/-- Each block uses disjoint physical edges. It yields one effective outer edge. -/
def blocks {k : ℕ} (inner : Outcome k → Bool) : (n : ℕ) → Outcome (k*n) → Outcome n
  | 0, _ => ()
  | n+1, x => let (y,z) := split (k*n) k x; (inner y, blocks inner n z)

private theorem mean_blocks (k n) (p : ℝ) (g : Outcome k → Bool) (h : Outcome n → ℝ) :
    mean (k*n) p (fun x => h (blocks g n x)) = mean n (reliability k g p) h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let q := reliability k g p
    change mean (k*n+k) p (fun x => h (g (split (k*n) k x).1, blocks g n (split (k*n) k x).2)) = _
    rw [mean_split (k*n) k p (fun y z => h (g y, blocks g n z))]
    have inner (y : Outcome k) : mean (k*n) p (fun z => h (g y, blocks g n z)) =
        if g y then mean n q (fun u => h (true,u)) else mean n q (fun u => h (false,u)) := by
      cases g y
      · exact ih (fun u => h (false,u))
      · exact ih (fun u => h (true,u))
    simp_rw [inner]; rw [mean_choice]; rfl

theorem replacement (k n) (g : Outcome k → Bool) (f : Outcome n → Bool) (p : ℝ) :
    reliability (k*n) (fun x => f (blocks g n x)) p = reliability n f (reliability k g p) :=
  mean_blocks k n p g (fun y => bit (f y))

def below : (n : ℕ) → Outcome n → Outcome n → Prop
  | 0, _, _ => True
  | n+1, (a,x), (b,y) => (a = true → b = true) ∧ below n x y

private theorem below_refl (n) (x : Outcome n) : below n x x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨id, ih x.2⟩

private theorem increasing_iff (n) (f : Outcome n → Bool) : increasing n f ↔
    ∀ x y, below n x y → f x = true → f y = true := by
  induction n with
  | zero =>
    constructor
    · intro _ x y _ hf; cases x; cases y; exact hf
    · intro _; trivial
  | succ n ih =>
    constructor
    · intro h ⟨a,x⟩ ⟨b,y⟩ le hf
      obtain ⟨head,tail⟩ := le
      cases a <;> cases b
      · exact (ih _).1 h.1 x y tail hf
      · exact (ih _).1 h.2.1 x y tail (h.2.2 x hf)
      · exact False.elim (Bool.noConfusion (head rfl))
      · exact (ih _).1 h.2.1 x y tail hf
    · intro h
      exact ⟨(ih _).2 (fun x y hxy => h (false,x) (false,y) ⟨id,hxy⟩),
        (ih _).2 (fun x y hxy => h (true,x) (true,y) ⟨id,hxy⟩),
        fun x => h (false,x) (true,x) ⟨fun _ => rfl, below_refl n x⟩⟩

private theorem split_below (r k) (x y : Outcome (r+k)) (h : below (r+k) x y) :
    below k (split r k x).1 (split r k y).1 ∧ below r (split r k x).2 (split r k y).2 := by
  induction k with
  | zero => exact ⟨trivial,h⟩
  | succ k ih =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y
    obtain ⟨left,right⟩ := ih x y h.2
    exact ⟨⟨h.1,left⟩,right⟩

private theorem blocks_below (k n) (g : Outcome k → Bool) (hg : increasing k g)
    (x y : Outcome (k*n)) (h : below (k*n) x y) : below n (blocks g n x) (blocks g n y) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨left,right⟩ := split_below (k*n) k x y h
    exact ⟨(increasing_iff k g).1 hg _ _ left, ih _ _ right⟩

private def node (x y : ℕ) := if x = 0 then 0 else if x = 11 then 1 else 2+(x-1)*11+y

private def rep (u : ℕ) :=
  if u = node 4 0 then node 3 0 else if u = node 6 0 then node 5 0 else
  if u = node 6 10 then node 5 10 else if u = node 8 10 then node 7 10 else u

private def deleted (x y : ℕ) : Bool :=
  (x == 0 && (y == 3 || y == 5)) || (x == 10 && (y == 5 || y == 7))

def gridEdges : List (ℕ × ℕ) := (List.range 11).flatMap fun x => (List.range 11).flatMap fun y =>
  let l := rep (node x y); let r := rep (node (x+1) y)
  (if deleted x y || l == r then [] else [(l,r)]) ++
    (if x+1 < 11 ∧ y > 0 then [(rep (node (x+1) (y-1)),r)] else [])

def gridVertices : List ℕ := ((List.range 112).map rep).eraseDups

theorem grid_size : gridEdges.length = 213 ∧ gridVertices.length = 108 := by decide +kernel

private def selected : (es : List (ℕ × ℕ)) → Outcome es.length → List (ℕ × ℕ)
  | [], _ => []
  | e::es, (b,x) => if b then e :: selected es x else selected es x

private theorem selected_subset (es) (x y : Outcome (List.length es)) (h : below es.length x y) :
    selected es x ⊆ selected es y := by
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y
    have ht := ih x y h.2; have hh := h.1
    cases a <;> cases b <;> simp_all [selected, List.subset_cons_of_subset]

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) := (u,v) ∈ es ∨ (v,u) ∈ es

noncomputable def event (es : List (ℕ × ℕ)) (x : Outcome es.length) : Bool := by
  classical exact decide (Relation.ReflTransGen (adj (selected es x)) 0 1)

private theorem event_inc (es) : increasing es.length (event es) := by
  classical
  apply (increasing_iff _ _).2
  intro x y h hx
  simp only [event, decide_eq_true_eq] at hx ⊢
  have sub := selected_subset es x y h
  apply Relation.ReflTransGen.mono (r := adj (selected es x)) (p := adj (selected es y)) ?_ 0 1 hx
  intro u v hab
  exact Or.imp (fun he => sub he) (fun he => sub he) hab

private theorem transfer_inc {n m : ℕ} (h : n = m) (f : Outcome n → Bool) (hf : increasing n f) :
    increasing m (h ▸ f) := by cases h; exact hf

noncomputable def grid : Outcome 213 → Bool := grid_size.1 ▸ event gridEdges

set_option maxRecDepth 8192 in
private theorem grid_inc : increasing 213 grid := by
  exact @transfer_inc gridEdges.length 213 grid_size.1 (event gridEdges) (event_inc gridEdges)

noncomputable def family : (d : ℕ) → Outcome (213^d) → Bool
  | 0, x => x.1
  | d+1, x => grid (blocks (family d) 213 x)

private theorem family_inc (d : ℕ) : increasing (213^d) (family d) := by
  induction d with
  | zero => exact ⟨trivial,trivial,fun _ _ => rfl⟩
  | succ d ih =>
    apply (increasing_iff _ _).2
    intro x y h; exact (increasing_iff _ _).1 grid_inc _ _ (blocks_below _ _ _ ih x y h)

private theorem family_prob (d : ℕ) : reliability (213^d) (family d) = (reliability 213 grid)^[d] := by
  funext p
  induction d with
  | zero => change (1-p)*0+p*1 = p; ring
  | succ d ih =>
    change reliability (213^d*213) (fun x => grid (blocks (family d) 213 x)) p = _
    rw [replacement, ih, Function.iterate_succ_apply']

def countA : ℕ := 6582018229284824168619876730229402019930943462534319453394436096
def countT : ℕ := 720651285218263586868295688492840019235622991840651046762212001016
noncomputable def slope : ℝ := 2458292974928726613784852090426088014122189135093253121963069599 / 2^208

theorem base_certificate (f : Outcome 213 → Bool) (ha : accepted 213 f = countA)
    (ht : openTotal 213 f = countT) : reliability 213 f (1/2) = 1/2 ∧
      HasDerivAt (reliability 213 f) slope (1/2) := by
  constructor
  · rw [half_count, ha]; norm_num [countA]
  · have hd := derivative_count 213 f
    rw [ha, ht] at hd
    apply hd.congr_deriv; norm_num [slope, countA, countT]

theorem iterated_bridges (n d) (g : Outcome n → Bool) (h : increasing n g)
    (f : Outcome 213 → Bool) (ha : accepted 213 f = countA) (ht : openTotal 213 f = countT)
    (hg : reliability n g = (reliability 213 f)^[d]) : bridges n g = slope^d / 2 := by
  obtain ⟨fixed, hd⟩ := base_certificate f ha ht
  have hp := half_russo n g h
  rw [hg] at hp
  have eq := hp.unique (HasDerivAt.iterate (1/2) hd fixed d)
  linarith

theorem slope_lower : (239/40 : ℝ) < slope := by norm_num [slope]

private theorem depth_compare {v a b : ℝ} (h : 4*(v+3) < a^3) (hp : a^3 ≤ b^3) :
    (v+3)/2 < (b/2)^3 := by linarith only [h, hp, show (b/2)^3 = b^3/8 by ring]

theorem depth_1024 : ((213 : ℝ)^1024 + 3) / 2 < (slope^1024 / 2)^3 := by
  have hn : (4 * (213^1024+3) * 40^(1024*3) : ℕ) < 239^(1024*3) := by decide +kernel
  have h : 4 * ((213 : ℝ)^1024 + 3) < (239/40 : ℝ)^(1024*3) := by
    rw [div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast hn
  rw [pow_mul] at h
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (239/40)^1024)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 239/40) slope_lower.le 1024) 3
  exact depth_compare h hp

theorem unbounded_cube_ratio (K : ℝ) (hK : 0 ≤ K) :
    ∃ d : ℕ, K^3 * (((213 : ℝ)^d+3)/2) < (slope^d/2)^3 := by
  have hs : 1 < slope^3 / 213 := by norm_num [slope]
  have ht := tendsto_pow_atTop_atTop_of_one_lt hs
  obtain ⟨d, hd⟩ := ((tendsto_atTop.1 ht) (16*K^3+1)).exists
  have hd' : 16*K^3 < (slope^3 / 213)^d := by linarith
  rw [div_pow, lt_div_iff₀ (by positivity)] at hd'
  have h1 : (1 : ℝ) ≤ 213^d := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ K^3 := by positivity
  refine ⟨d, ?_⟩
  have hh : (slope^3)^d = (slope^d)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hh] at hd'
  nlinarith [mul_nonneg h2 (sub_nonneg.mpr h1), show (slope^d/2)^3 = (slope^d)^3/8 by ring]

/-- Vertex counting starts with one edge. Each of its replacements contributes 106 new vertices. -/
def vertices : ℕ → ℕ
  | 0 => 2
  | d+1 => vertices d + 106 * 213^d

theorem vertex_formula (d) : 2 * vertices d = 213^d + 3 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [vertices, Nat.mul_add, ih, pow_succ]; ring

/-- The two concrete finite counts are the inputs independently checked by the two GMP programs. -/
theorem grid_conclusion (ha : accepted 213 grid = countA) (ht : openTotal 213 grid = countT) :
    (vertices 1024 : ℝ) < (bridges (213^1024) (family 1024))^3 ∧
    ∀ K : ℝ, 0 ≤ K → ∃ d, K^3 * (vertices d : ℝ) < (bridges (213^d) (family d))^3 := by
  have v (d) : (vertices d : ℝ) = ((213:ℝ)^d+3)/2 := by
    have hv : (2:ℝ) * (vertices d : ℝ) = (213:ℝ)^d+3 := by exact_mod_cast vertex_formula d
    linarith
  have b (d) := iterated_bridges _ d (family d) (family_inc d) grid ha ht (family_prob d)
  constructor
  · rw [v, b]; exact depth_1024
  · intro K hK; obtain ⟨d, hd⟩ := unbounded_cube_ratio K hK
    exact ⟨d, by rw [v, b]; exact hd⟩

end BridgeCubeRoot
