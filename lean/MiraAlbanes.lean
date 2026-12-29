/-
  MiraAlbanes.lean — Standalone zero-dependency Lean 4.16.0 formalization
  for "Hermitian-Gauge Realizability, Exact Obstructions, and Real Stability
  for Mira-Albanés's Cycle-Matching Polynomial"

  Zero external dependencies, zero `sorry`, zero `Classical.choice`, zero custom axioms.
-/

namespace MiraAlbanes

/-! ### Section 1: Exact Taylor coefficients of `tan(x)` and monotonicity bounds -/

/-- Exact rational representation `(num, den)` with `den > 0`. -/
structure QPair where
  num : Int
  den : Int
  den_pos : 0 < den

def QPair.lt (a b : QPair) : Prop :=
  a.num * b.den < b.num * a.den

def QPair.eq (a b : QPair) : Prop :=
  a.num * b.den = b.num * a.den

def c2  : QPair := ⟨1, 1, by omega⟩
def c4  : QPair := ⟨1, 3, by omega⟩
def c6  : QPair := ⟨2, 15, by omega⟩
def c8  : QPair := ⟨17, 315, by omega⟩
def c10 : QPair := ⟨62, 2835, by omega⟩

def qZero : QPair := ⟨0, 1, by omega⟩
def qOne  : QPair := ⟨1, 1, by omega⟩

/-- Verify that `c2, c4, c6, c8, c10` satisfy the exact power-series identity
    `tan(x) * cos(x) = sin(x)` at degrees 3, 5, 7, 9 (cleared of denominators),
    together with the strict decreasing chain `0 < c10 < c8 < c6 < c4 = 1/3 < 1`. -/
theorem tanh_c4_c6_c8_bounds :
    -- [x^3]: c4 - c2/2! = -1/3!
    (6 * c4.num * c2.den - 3 * c2.num * c4.den = -1 * c4.den * c2.den) ∧
    -- [x^5]: c6 - c4/2! + c2/4! = 1/5!  (multiplied by 120 * 15 = 1800)
    (120 * c6.num * 1 - 60 * c4.num * 5 + 5 * c2.num * 15 = 15) ∧
    -- [x^7]: c8 - c6/2! + c4/4! - c2/6! = -1/7!  (multiplied by 5040)
    (16 * c8.num - 168 * c6.num + 70 * c4.num - 7 * c2.num = -1) ∧
    -- [x^9]: c10 - c8/2! + c6/4! - c4/6! + c2/8! = 1/9!  (multiplied by 362880)
    (128 * c10.num - 576 * c8.num + 1008 * c6.num - 168 * c4.num + 9 * c2.num = 1) ∧
    -- Strict decreasing bounds: 0 < c10 < c8 < c6 < c4 = 1/3 < 1
    QPair.lt qZero c10 ∧
    QPair.lt c10 c8 ∧
    QPair.lt c8 c6 ∧
    QPair.lt c6 c4 ∧
    QPair.eq c4 ⟨1, 3, by omega⟩ ∧
    QPair.lt c4 qOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [QPair.lt, QPair.eq, c2, c4, c6, c8, c10, qZero, qOne]

/-! ### Section 2: Concrete Hermitian-Gauge Ring `Z[√8, i]` and `C_4` 4×4 Determinant Identity -/

/-- Exact ring `Z[√8]`, representing `a + b√8`. -/
structure ZSqrt8 where
  a : Int
  b : Int
  deriving DecidableEq

def ZSqrt8.zero : ZSqrt8 := ⟨0, 0⟩
def ZSqrt8.ofInt (n : Int) : ZSqrt8 := ⟨n, 0⟩
def ZSqrt8.add (x y : ZSqrt8) : ZSqrt8 := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt8.sub (x y : ZSqrt8) : ZSqrt8 := ⟨x.a - y.a, x.b - y.b⟩
def ZSqrt8.mul (x y : ZSqrt8) : ZSqrt8 := ⟨x.a * y.a + 8 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Exact ring `Z[√8, i]`, representing `re + i * im`. -/
structure ZSqrt8I where
  re : ZSqrt8
  im : ZSqrt8
  deriving DecidableEq

def ZSqrt8I.ofInt (n : Int) : ZSqrt8I := ⟨ZSqrt8.ofInt n, ZSqrt8.zero⟩
def ZSqrt8I.add (x y : ZSqrt8I) : ZSqrt8I := ⟨ZSqrt8.add x.re y.re, ZSqrt8.add x.im y.im⟩
def ZSqrt8I.sub (x y : ZSqrt8I) : ZSqrt8I := ⟨ZSqrt8.sub x.re y.re, ZSqrt8.sub x.im y.im⟩
def ZSqrt8I.mul (x y : ZSqrt8I) : ZSqrt8I :=
  ⟨ZSqrt8.sub (ZSqrt8.mul x.re y.re) (ZSqrt8.mul x.im y.im),
   ZSqrt8.add (ZSqrt8.mul x.re y.im) (ZSqrt8.mul x.im y.re)⟩

instance : Add ZSqrt8I := ⟨ZSqrt8I.add⟩
instance : Sub ZSqrt8I := ⟨ZSqrt8I.sub⟩
instance : Mul ZSqrt8I := ⟨ZSqrt8I.mul⟩

/-- Gauge weight `3 * e^{i θ_4} = 1 + i√8` where `cos θ_4 = 1/3, sin θ_4 = √8/3`. -/
def gaugeW : ZSqrt8I := ⟨⟨1, 0⟩, ⟨0, 1⟩⟩

/-- Conjugate gauge weight `3 * e^{-i θ_4} = 1 - i√8`. -/
def gaugeWBar : ZSqrt8I := ⟨⟨1, 0⟩, ⟨0, -1⟩⟩

/-- Verify `|3 e^{i θ_4}|^2 = 9`. -/
theorem gaugeW_norm_sq : gaugeW * gaugeWBar = ZSqrt8I.ofInt 9 := by
  rfl

/-- Exact 3×3 determinant over `Z[√8, i]`. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZSqrt8I) : ZSqrt8I :=
  ZSqrt8I.add
    (ZSqrt8I.sub
      (ZSqrt8I.mul a00 (ZSqrt8I.sub (ZSqrt8I.mul a11 a22) (ZSqrt8I.mul a12 a21)))
      (ZSqrt8I.mul a01 (ZSqrt8I.sub (ZSqrt8I.mul a10 a22) (ZSqrt8I.mul a12 a20))))
    (ZSqrt8I.mul a02 (ZSqrt8I.sub (ZSqrt8I.mul a10 a21) (ZSqrt8I.mul a11 a20)))

/-- Exact 4×4 determinant over `Z[√8, i]` via Laplace expansion along row 0. -/
def det4 (M : Nat → Nat → ZSqrt8I) : ZSqrt8I :=
  let c0 := det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)
  let c1 := det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3)
  let c2 := det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3)
  let c3 := det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)
  ZSqrt8I.sub
    (ZSqrt8I.add
      (ZSqrt8I.sub (ZSqrt8I.mul (M 0 0) c0) (ZSqrt8I.mul (M 0 1) c1))
      (ZSqrt8I.mul (M 0 2) c2))
    (ZSqrt8I.mul (M 0 3) c3)

/-- The scaled Hermitian-gauge matrix `3 * (diag(x1, x2, x3, x4) + H_{C_4})`:
    real entries `3` on edges `(0,1), (1,2), (2,3)` and `1 ± i√8` on edge `(3,0)`. -/
def hermitianC4Matrix (x1 x2 x3 x4 : Int) : Nat → Nat → ZSqrt8I
  | 0, 0 => ZSqrt8I.ofInt (3 * x1)
  | 1, 1 => ZSqrt8I.ofInt (3 * x2)
  | 2, 2 => ZSqrt8I.ofInt (3 * x3)
  | 3, 3 => ZSqrt8I.ofInt (3 * x4)
  | 0, 1 => ZSqrt8I.ofInt 3
  | 1, 0 => ZSqrt8I.ofInt 3
  | 1, 2 => ZSqrt8I.ofInt 3
  | 2, 1 => ZSqrt8I.ofInt 3
  | 2, 3 => ZSqrt8I.ofInt 3
  | 3, 2 => ZSqrt8I.ofInt 3
  | 3, 0 => gaugeW
  | 0, 3 => gaugeWBar
  | _, _ => ZSqrt8I.ofInt 0

/-- **Theorem 1 (Formalized Multivariate `C_4` Witness):**
    For all `x1, x2, x3, x4 : Int`, the exact 4×4 Hermitian determinant
    `det(3 * (diag(x1, x2, x3, x4) + H_{C_4}))` in `Z[√8, i]` has identically
    vanishing `√8` and `i` components and equals
    `81 * (x1 x2 x3 x4 - (x1 x2 + x2 x3 + x3 x4 + x4 x1) + 4/3) = 81 * Pbar_{C_4}(x1,x2,x3,x4)`. -/
theorem hermitian_C4_det_identity (x1 x2 x3 x4 : Int) :
    det4 (hermitianC4Matrix x1 x2 x3 x4) =
      ZSqrt8I.ofInt (81 * x1 * x2 * x3 * x4
        - 81 * (x1 * x2 + x2 * x3 + x3 * x4 + x4 * x1) + 108) := by
  dsimp only [det4, det3, hermitianC4Matrix, gaugeW, gaugeWBar,
    ZSqrt8I.ofInt, ZSqrt8.ofInt, ZSqrt8.zero,
    ZSqrt8I.mul, ZSqrt8I.add, ZSqrt8I.sub,
    ZSqrt8.mul, ZSqrt8.add, ZSqrt8.sub]
  simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero,
    Int.zero_sub, Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  congr 1
  · congr 1
    -- Real rational component (the √8 component is auto-discharged by `congr 1`)
    have h33 : (3 : Int) * 3 = 9 := rfl
    have ha : 3 * x3 * (3 * x4) = 9 * (x3 * x4) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hb : 3 * x2 * (9 * (x3 * x4) - 9) = 27 * (x2 * x3 * x4) - 27 * x2 := by
      rw [Int.mul_sub]
      have h1 : 3 * x2 * (9 * (x3 * x4)) = 27 * (x2 * x3 * x4) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h2 : 3 * x2 * 9 = 27 * x2 := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hc : 3 * x1 * (27 * (x2 * x3 * x4) - 27 * x2 - 27 * x4)
        = 81 * (x1 * x2 * x3 * x4) - 81 * (x1 * x2) - 81 * (x1 * x4) := by
      rw [Int.mul_sub, Int.mul_sub]
      have h1 : 3 * x1 * (27 * (x2 * x3 * x4)) = 81 * (x1 * x2 * x3 * x4) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h2 : 3 * x1 * (27 * x2) = 81 * (x1 * x2) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h3 : 3 * x1 * (27 * x4) = 81 * (x1 * x4) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hd : 3 * x2 * (3 * x3) = 9 * (x2 * x3) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have he : 3 * (3 * (3 * x4)) = 27 * x4 := by omega
    rw [h33, ha, hb, hd, he, hc]
    have hf : 81 * (x1 * x2 * x3 * x4) = 81 * x1 * x2 * x3 * x4 := by
      simp [Int.mul_assoc]
    have hg : 81 * (x1 * x2 + x2 * x3 + x3 * x4 + x4 * x1)
        = 81 * (x1 * x2) + 81 * (x2 * x3) + 81 * (x3 * x4) + 81 * (x1 * x4) := by
      have hx : x4 * x1 = x1 * x4 := Int.mul_comm x4 x1
      rw [hx]; omega
    rw [hf, hg]
    omega
  · congr 1
    -- √8 component of imaginary part (rational component auto-discharged by `congr 1`)
    have h : 3 * x2 * (3 * x3) = 9 * (x2 * x3) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

/-! ### Section 3: Theorem 2 — Sharp Hermitian-Gauge Obstruction at Cycle Rank 2 -/

private theorem sq_le_of_abs_le {u v : Int} (h1 : -v ≤ u) (h2 : u ≤ v) : u * u ≤ v * v := by
  have hpos : 0 ≤ (v - u) * (v + u) := Int.mul_nonneg (by omega) (by omega)
  have hexp : (v - u) * (v + u) = v * v - u * u := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : u * v = v * u := Int.mul_comm u v
    omega
  omega

/-- **Theorem 2 (Algebraic Core of the Hermitian-Gauge Obstruction):**
    For all rationals `x = a/D, y = b/D, z = c/D` in `(0, 1/3]` (common denominator `D > 0`),
    the cycle-holonomy relation `z = x y ± √((1 - x²)(1 - y²))` is impossible:
    `(c D - a b)² ≠ (D² - a²)(D² - b²)`. -/
theorem hermitian_gauge_obstruction_K23 (D a b c : Int)
    (hD : 0 < D)
    (ha0 : 0 < a) (ha1 : 3 * a ≤ D)
    (hb0 : 0 < b) (hb1 : 3 * b ≤ D)
    (hc0 : 0 < c) (hc1 : 3 * c ≤ D) :
    (c * D - a * b) * (c * D - a * b) ≠ (D * D - a * a) * (D * D - b * b) := by
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hD4 : 0 < (D * D) * (D * D) := Int.mul_pos hD2 hD2
  have ha_sq : (3 * a) * (3 * a) ≤ D * D := sq_le_of_abs_le (by omega) ha1
  have ha_lb : 8 * (D * D) ≤ 9 * (D * D - a * a) := by
    have : (3 * a) * (3 * a) = 9 * (a * a) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hb_sq : (3 * b) * (3 * b) ≤ D * D := sq_le_of_abs_le (by omega) hb1
  have hb_lb : 8 * (D * D) ≤ 9 * (D * D - b * b) := by
    have : (3 * b) * (3 * b) = 9 * (b * b) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have h_rhs_lb : 64 * ((D * D) * (D * D)) ≤ 81 * ((D * D - a * a) * (D * D - b * b)) := by
    have hm1 : 8 * (D * D) * (8 * (D * D)) ≤ 9 * (D * D - a * a) * (8 * (D * D)) :=
      Int.mul_le_mul_of_nonneg_right ha_lb (by omega)
    have hm2 : 9 * (D * D - a * a) * (8 * (D * D)) ≤ 9 * (D * D - a * a) * (9 * (D * D - b * b)) :=
      Int.mul_le_mul_of_nonneg_left hb_lb (by omega)
    have htr := Int.le_trans hm1 hm2
    have hl : 8 * (D * D) * (8 * (D * D)) = 64 * ((D * D) * (D * D)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : 9 * (D * D - a * a) * (9 * (D * D - b * b))
        = 81 * ((D * D - a * a) * (D * D - b * b)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hcd_pos : 0 < c * D := Int.mul_pos hc0 hD
  have hcd_ub : 3 * (c * D) ≤ D * D := by
    have := Int.mul_le_mul_of_nonneg_right hc1 (by omega : 0 ≤ D)
    have : 3 * c * D = 3 * (c * D) := Int.mul_assoc 3 c D
    omega
  have hab_pos : 0 < a * b := Int.mul_pos ha0 hb0
  have hab_ub : 9 * (a * b) ≤ D * D := by
    have hm1 : (3 * a) * (3 * b) ≤ D * (3 * b) :=
      Int.mul_le_mul_of_nonneg_right ha1 (by omega)
    have hm2 : D * (3 * b) ≤ D * D :=
      Int.mul_le_mul_of_nonneg_left hb1 (by omega)
    have htr := Int.le_trans hm1 hm2
    have : (3 * a) * (3 * b) = 9 * (a * b) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hdiff_sq : (3 * (c * D - a * b)) * (3 * (c * D - a * b)) ≤ (D * D) * (D * D) :=
    sq_le_of_abs_le (by omega) (by omega)
  have h_lhs_ub : 81 * ((c * D - a * b) * (c * D - a * b)) ≤ 9 * ((D * D) * (D * D)) := by
    have : (3 * (c * D - a * b)) * (3 * (c * D - a * b))
        = 9 * ((c * D - a * b) * (c * D - a * b)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  intro heq
  rw [heq] at h_lhs_ub
  omega

/-! ### Section 4: Theorem 3(a) — Complete Graph `K_n` Polynomial Recurrence -/

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp [binom, binom_eq_zero_of_lt (by omega : n < k),
            binom_eq_zero_of_lt (by omega : n < k + 1)]

/-- Alternating sign `(-1)^k`. -/
def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1

theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Finite sum `∑_{k=0}^{m-1} f k`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

theorem sumRange_congr {m : Nat} {f g : Nat → Int} (h : ∀ k, k < m → f k = g k) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun k => f k + g k) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumRange, ih]; omega

theorem sumRange_mul_left (c : Int) (m : Nat) (f : Nat → Int) :
    sumRange m (fun k => c * f k) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih, Int.mul_add]

theorem sumRange_neg (m : Nat) (f : Nat → Int) :
    sumRange m (fun k => -f k) = -sumRange m f := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumRange, ih]; omega

theorem sumRange_shift (m : Nat) (f : Nat → Int) :
    sumRange (m + 1) f = f 0 + sumRange m (fun k => f (k + 1)) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    calc sumRange (m + 2) f
        = sumRange (m + 1) f + f (m + 1) := rfl
      _ = f 0 + sumRange m (fun k => f (k + 1)) + f (m + 1) := by rw [ih]
      _ = f 0 + (sumRange m (fun k => f (k + 1)) + f (m + 1)) := by omega
      _ = f 0 + sumRange (m + 1) (fun k => f (k + 1)) := rfl

theorem sumRange_eq_of_zero_above {m1 m2 : Nat} {f : Nat → Int}
    (hle : m1 ≤ m2) (hz : ∀ k, m1 ≤ k → k < m2 → f k = 0) :
    sumRange m1 f = sumRange m2 f := by
  induction m2 with
  | zero =>
    have : m1 = 0 := by omega
    subst this; rfl
  | succ m2 ih =>
    by_cases h : m1 ≤ m2
    · rw [sumRange, hz m2 h (by omega), Int.add_zero]
      exact ih h (fun k hk1 hk2 => hz k hk1 (by omega))
    · have : m1 = m2 + 1 := by omega
      subst this; rfl

/-- Exact polynomial `D_n(x) = ∑_{k=0}^{⌊n/2⌋} (-1)^k C(n, 2k) x^{n - 2k}`. -/
def completePoly (n : Nat) (x : Int) : Int :=
  sumRange (n / 2 + 1) (fun k => altSign k * (binom n (2 * k) : Int) * x ^ (n - 2 * k))

/-- Complementary odd-index sum `E_n(x) = ∑_{k=0}^{⌊(n-1)/2⌋} (-1)^k C(n, 2k+1) x^{n - 2k - 1}`. -/
def completePolyOdd (n : Nat) (x : Int) : Int :=
  sumRange ((n + 1) / 2) (fun k => altSign k * (binom n (2 * k + 1) : Int) * x ^ (n - 2 * k - 1))

private theorem completePoly_eq_full (n : Nat) (x : Int) :
    completePoly n x =
      sumRange (n + 1) (fun k => altSign k * (binom n (2 * k) : Int) * x ^ (n - 2 * k)) := by
  unfold completePoly
  apply sumRange_eq_of_zero_above (by omega)
  intro k hk _
  rw [binom_eq_zero_of_lt (by omega : n < 2 * k)]
  simp

private theorem completePolyOdd_eq_full (n : Nat) (x : Int) :
    completePolyOdd n x =
      sumRange (n + 1) (fun k => altSign k * (binom n (2 * k + 1) : Int) * x ^ (n - 2 * k - 1)) := by
  unfold completePolyOdd
  apply sumRange_eq_of_zero_above (by omega)
  intro k hk _
  rw [binom_eq_zero_of_lt (by omega : n < 2 * k + 1)]
  simp

private theorem int_pow_succ (x : Int) (m : Nat) : x ^ (m + 1) = x ^ m * x := by
  rfl

private theorem completePoly_step (n : Nat) (x : Int) :
    completePoly (n + 1) x = x * completePoly n x - completePolyOdd n x := by
  rw [completePoly_eq_full (n + 1), completePoly_eq_full n, completePolyOdd_eq_full n]
  rw [sumRange_shift (n + 1)]
  have h0 : altSign 0 * (binom (n + 1) (2 * 0) : Int) * x ^ (n + 1 - 2 * 0) = x ^ (n + 1) := by
    simp [altSign, binom]
  rw [h0]
  have hsplit : sumRange (n + 1)
      (fun k => altSign (k + 1) * (binom (n + 1) (2 * (k + 1)) : Int) * x ^ (n + 1 - 2 * (k + 1)))
      = sumRange (n + 1) (fun k =>
          -(altSign k * (binom n (2 * k + 1) : Int) * x ^ (n - 2 * k - 1))
          + x * (altSign (k + 1) * (binom n (2 * (k + 1)) : Int) * x ^ (n - 2 * (k + 1)))) := by
    apply sumRange_congr
    intro k _
    have hb : (binom (n + 1) (2 * (k + 1)) : Int)
        = (binom n (2 * k + 1) : Int) + (binom n (2 * (k + 1)) : Int) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, binom]
      exact Int.natCast_add _ _
    rw [hb, Int.mul_add, Int.add_mul]
    have h1 : altSign (k + 1) * (binom n (2 * k + 1) : Int) * x ^ (n + 1 - 2 * (k + 1))
        = -(altSign k * (binom n (2 * k + 1) : Int) * x ^ (n - 2 * k - 1)) := by
      rw [altSign_succ]
      have hexp : n + 1 - 2 * (k + 1) = n - 2 * k - 1 := by omega
      rw [hexp, Int.neg_mul, Int.neg_mul]
    have h2 : altSign (k + 1) * (binom n (2 * (k + 1)) : Int) * x ^ (n + 1 - 2 * (k + 1))
        = x * (altSign (k + 1) * (binom n (2 * (k + 1)) : Int) * x ^ (n - 2 * (k + 1))) := by
      by_cases hle : 2 * (k + 1) ≤ n
      · have hexp : n + 1 - 2 * (k + 1) = (n - 2 * (k + 1)) + 1 := by omega
        rw [hexp, int_pow_succ]
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      · rw [binom_eq_zero_of_lt (by omega : n < 2 * (k + 1))]
        simp
    rw [h1, h2]
  rw [hsplit, sumRange_add, sumRange_neg, sumRange_mul_left]
  -- Now relate `x^(n+1) + x * sumRange (n+1) (f (k+1))` to `x * sumRange (n+1) f`
  have hshift : x * sumRange (n + 1) (fun k => altSign k * (binom n (2 * k) : Int) * x ^ (n - 2 * k))
      = x ^ (n + 1) + x * sumRange (n + 1)
          (fun k => altSign (k + 1) * (binom n (2 * (k + 1)) : Int) * x ^ (n - 2 * (k + 1))) := by
    have hext : sumRange (n + 1) (fun k => altSign k * (binom n (2 * k) : Int) * x ^ (n - 2 * k))
        = sumRange (n + 2) (fun k => altSign k * (binom n (2 * k) : Int) * x ^ (n - 2 * k)) := by
      apply sumRange_eq_of_zero_above (by omega)
      intro k hk1 hk2
      rw [binom_eq_zero_of_lt (by omega : n < 2 * k)]
      simp
    rw [hext, sumRange_shift (n + 1)]
    have hz : altSign 0 * (binom n (2 * 0) : Int) * x ^ (n - 2 * 0) = x ^ n := by
      simp [altSign, binom]
    rw [hz, Int.mul_add, int_pow_succ, Int.mul_comm (x ^ n) x]
  omega

private theorem completePolyOdd_step (n : Nat) (x : Int) :
    completePolyOdd (n + 1) x = completePoly n x + x * completePolyOdd n x := by
  rw [completePolyOdd_eq_full (n + 1), completePoly_eq_full n, completePolyOdd_eq_full n]
  have htop : sumRange (n + 2)
      (fun k => altSign k * (binom (n + 1) (2 * k + 1) : Int) * x ^ (n + 1 - 2 * k - 1))
      = sumRange (n + 1)
          (fun k => altSign k * (binom (n + 1) (2 * k + 1) : Int) * x ^ (n + 1 - 2 * k - 1)) := by
    symm
    apply sumRange_eq_of_zero_above (by omega)
    intro k hk1 hk2
    rw [binom_eq_zero_of_lt (by omega : n + 1 < 2 * k + 1)]
    simp
  rw [htop]
  have hsplit : sumRange (n + 1)
      (fun k => altSign k * (binom (n + 1) (2 * k + 1) : Int) * x ^ (n + 1 - 2 * k - 1))
      = sumRange (n + 1) (fun k =>
          altSign k * (binom n (2 * k) : Int) * x ^ (n - 2 * k)
          + x * (altSign k * (binom n (2 * k + 1) : Int) * x ^ (n - 2 * k - 1))) := by
    apply sumRange_congr
    intro k _
    have hb : (binom (n + 1) (2 * k + 1) : Int)
        = (binom n (2 * k) : Int) + (binom n (2 * k + 1) : Int) := by
      rw [binom]
      exact Int.natCast_add _ _
    rw [hb, Int.mul_add, Int.add_mul]
    have h1 : n + 1 - 2 * k - 1 = n - 2 * k := by omega
    rw [h1]
    have h2 : altSign k * (binom n (2 * k + 1) : Int) * x ^ (n - 2 * k)
        = x * (altSign k * (binom n (2 * k + 1) : Int) * x ^ (n - 2 * k - 1)) := by
      by_cases hle : 2 * k + 1 ≤ n
      · have hexp : n - 2 * k = (n - 2 * k - 1) + 1 := by omega
        rw [hexp, int_pow_succ]
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      · rw [binom_eq_zero_of_lt (by omega : n < 2 * k + 1)]
        simp
    rw [h2]
  rw [hsplit, sumRange_add, sumRange_mul_left]

/-- **Theorem 3(a) (Exact Two-Step Chebyshev/Binomial Recurrence for Complete Graphs `K_n`):**
    For all `n : Nat` and `x : Int`,
    `D_{n+2}(x) = 2 x D_{n+1}(x) - (x² + 1) D_n(x)`. -/
theorem complete_graph_recurrence (n : Nat) (x : Int) :
    completePoly (n + 2) x = 2 * x * completePoly (n + 1) x - (x * x + 1) * completePoly n x := by
  rw [completePoly_step (n + 1), completePolyOdd_step n, completePoly_step n]
  have h1 : x * (x * completePoly n x - completePolyOdd n x)
      = (x * x) * completePoly n x - x * completePolyOdd n x := by
    rw [Int.mul_sub, Int.mul_assoc]
  have h2 : 2 * x * (x * completePoly n x - completePolyOdd n x)
      = 2 * ((x * x) * completePoly n x) - 2 * (x * completePolyOdd n x) := by
    rw [Int.mul_sub]
    have ha : 2 * x * (x * completePoly n x) = 2 * ((x * x) * completePoly n x) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hb : 2 * x * completePolyOdd n x = 2 * (x * completePolyOdd n x) := by
      simp [Int.mul_assoc]
    rw [ha, hb]
  have h3 : (x * x + 1) * completePoly n x = (x * x) * completePoly n x + completePoly n x := by
    rw [Int.add_mul, Int.one_mul]
  rw [h1, h2, h3]
  omega

/-! ### Section 5: Theorem 3(d) — All `C_4`-Books `B_m` (`m ≥ 2`) -/

/-- Core cubic factor `H_m(v) = 15 v³ - 30 m v² + (15 m² - 40 m) v + 13 m (m - 1)` of `B_m`. -/
def H_book (m : Nat) (v : Int) : Int :=
  let mi : Int := m
  15 * v * v * v - 30 * mi * v * v + (15 * mi * mi - 40 * mi) * v + 13 * mi * (mi - 1)

/-- **Theorem 3(d) (Universal Sign-Change Certificate for All `C_4`-Books `B_m`, `m ≥ 2`):**
    For every `m ≥ 2`, `H_m(-1) < 0`, `H_m(0) > 0`, and `H_m(m) < 0`, certifying three distinct
    real roots `v₁ ∈ (-1, 0)`, `v₂ ∈ (0, m)`, `v₃ ∈ (m, +∞)` and hence real-rootedness of
    `Pbar_{B_m}(x)` for all `m ≥ 2`. -/
theorem c4_book_sign_changes (m : Nat) (hm : m ≥ 2) :
    H_book m (-1) < 0 ∧ H_book m 0 > 0 ∧ H_book m (m : Int) < 0 := by
  have hm_i : (2 : Int) ≤ (m : Int) := by omega
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hm2_pos : (0 : Int) < (m : Int) * (m : Int) := Int.mul_pos hm_pos hm_pos
  have hprod : (0 : Int) < (m : Int) * ((m : Int) - 1) := Int.mul_pos hm_pos (by omega)
  refine ⟨?_, ?_, ?_⟩
  · -- H_m(-1) = -2 m² - 3 m - 15 < 0
    unfold H_book
    have heval : 15 * (-1) * (-1) * (-1) - 30 * (m : Int) * (-1) * (-1)
        + (15 * (m : Int) * (m : Int) - 40 * (m : Int)) * (-1) + 13 * (m : Int) * ((m : Int) - 1)
        = -2 * ((m : Int) * (m : Int)) - 3 * (m : Int) - 15 := by
      have h1 : 13 * (m : Int) * ((m : Int) - 1) = 13 * ((m : Int) * (m : Int)) - 13 * (m : Int) := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
      have h2 : (15 * (m : Int) * (m : Int) - 40 * (m : Int)) * (-1)
          = -15 * ((m : Int) * (m : Int)) + 40 * (m : Int) := by
        rw [Int.sub_mul]
        have : 15 * (m : Int) * (m : Int) = 15 * ((m : Int) * (m : Int)) := Int.mul_assoc _ _ _
        omega
      rw [h1, h2]; omega
    rw [heval]
    omega
  · -- H_m(0) = 13 m (m - 1) > 0
    unfold H_book
    have h0 : 15 * (0 : Int) * 0 * 0 - 30 * (m : Int) * 0 * 0
        + (15 * (m : Int) * (m : Int) - 40 * (m : Int)) * 0 + 13 * (m : Int) * ((m : Int) - 1)
        = 13 * ((m : Int) * ((m : Int) - 1)) := by
      simp [Int.mul_assoc]
    rw [h0]
    omega
  · -- H_m(m) = -27 m² - 13 m < 0
    unfold H_book
    have heval : 15 * (m : Int) * (m : Int) * (m : Int)
        - 30 * (m : Int) * (m : Int) * (m : Int)
        + (15 * (m : Int) * (m : Int) - 40 * (m : Int)) * (m : Int)
        + 13 * (m : Int) * ((m : Int) - 1)
        = -27 * ((m : Int) * (m : Int)) - 13 * (m : Int) := by
      have h1 : (15 * (m : Int) * (m : Int) - 40 * (m : Int)) * (m : Int)
          = 15 * (m : Int) * (m : Int) * (m : Int) - 40 * ((m : Int) * (m : Int)) := by
        rw [Int.sub_mul, Int.mul_assoc 40 (m : Int) (m : Int)]
      have h2 : 13 * (m : Int) * ((m : Int) - 1)
          = 13 * ((m : Int) * (m : Int)) - 13 * (m : Int) := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
      have h3 : 30 * (m : Int) * (m : Int) * (m : Int)
          = 2 * (15 * (m : Int) * (m : Int) * (m : Int)) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2, h3]
      omega
    rw [heval]
    omega

/-- Explicit polynomial factorization identity for `B_2`:
    `15 * Pbar_{B_2}(x) = 15 x⁶ - 105 x⁴ + 145 x² - 29 = H_2(x² - 1)`. -/
theorem c4_book_factorization_m2 (x : Int) :
    15 * x ^ 6 - 105 * x ^ 4 + 145 * x ^ 2 - 29 = H_book 2 (x * x - 1) := by
  dsimp only [H_book]
  have hx2 : x ^ 2 = x * x := by simp [Int.pow_succ, Int.pow_zero]
  have hx4 : x ^ 4 = (x * x) * (x * x) := by
    simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  have hx6 : x ^ 6 = (x * x) * (x * x) * (x * x) := by
    simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
  rw [hx2, hx4, hx6]
  generalize x * x = u
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  rw [h2]
  have hsq : (u - 1) * (u - 1) = u * u - 2 * u + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hcub : (u - 1) * (u - 1) * (u - 1) = u * u * u - 3 * (u * u) + 3 * u - 1 := by
    rw [hsq, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have h1 : 2 * u * u = 2 * (u * u) := Int.mul_assoc 2 u u
    omega
  have ha : 15 * (u - 1) * (u - 1) * (u - 1) = 15 * ((u - 1) * (u - 1) * (u - 1)) := by
    simp [Int.mul_assoc]
  have hb : 30 * 2 * (u - 1) * (u - 1) = 60 * ((u - 1) * (u - 1)) := by
    simp [Int.mul_assoc]
  rw [ha, hb, hcub, hsq]
  omega

/-! ### Section 6: Theorem 4 — Exact Cycle-Weight Range on `K_4` -/

/-- **Theorem 4 (Sharp Cycle-Weight Real-Rootedness Window on `K_4`):**
    For `w = w_num / w_den` (`w_den > 0`), the biquadratic `x⁴ - 6 x² + 3 + 3w`
    is real-rooted (nonnegative discriminant `24 - 12w ≥ 0` and nonnegative root product
    `3 + 3w ≥ 0`) iff `-1 ≤ w ≤ 2`, and Mira-Albanés's value `w_4 = -2/3` lies strictly
    in the interior `(-1, 2)`. -/
theorem c4_weight_range_K4 :
    (∀ (w_num w_den : Int), 0 < w_den →
      ((24 * w_den - 12 * w_num ≥ 0 ∧ 3 * w_den + 3 * w_num ≥ 0) ↔
       (-w_den ≤ w_num ∧ w_num ≤ 2 * w_den))) ∧
    (-3 < (-2 : Int) ∧ (-2 : Int) < 2 * 3 ∧
     24 * (3 : Int) - 12 * (-2) > 0 ∧ 3 * (3 : Int) + 3 * (-2) > 0) := by
  refine ⟨?_, ⟨by omega, by omega, by omega, by omega⟩⟩
  intro w_num w_den _
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

/-! ### Section 7: Exact Real-Rootedness Certificates for `C_4, K_4, K_{2,3}, K_{3,3}, B_2, B_3, Q_3` -/

def P_C4_u (u : Int) : Int := 3 * u * u - 12 * u + 4
def P_K4_u (u : Int) : Int := u * u - 6 * u + 1
def P_K23_u (u : Int) : Int := u * u - 6 * u + 4
def P_K33_u (u : Int) : Int := 5 * u * u * u - 45 * u * u + 60 * u - 8
def P_B2_u (u : Int) : Int := 15 * u * u * u - 105 * u * u + 145 * u - 29
def P_B3_core_u (u : Int) : Int := 5 * u * u * u - 45 * u * u + 80 * u - 14
def P_Q3_u (u : Int) : Int :=
  105 * u * u * u * u - 1260 * u * u * u + 3990 * u * u - 3388 * u + 513

/-- **Exact Root-Bracketing Sign-Alternation Certificates:**
    Strict sign alternation at integer values of `u = x² ≥ 0` certifies that every
    root of `Pbar_G(x)` is real and simple (except the explicit `±1` factor in `B_3`)
    for `C_4, K_4, K_{2,3}, K_{3,3}, B_2, B_3, Q_3`. -/
theorem exact_real_rooted_certificates :
    -- C_4: 2 positive roots in u = x² -> 4 distinct real roots
    (P_C4_u 0 > 0 ∧ P_C4_u 1 < 0 ∧ P_C4_u 4 > 0) ∧
    -- K_4: 2 positive roots in u = x² -> 4 distinct real roots
    (P_K4_u 0 > 0 ∧ P_K4_u 1 < 0 ∧ P_K4_u 6 > 0) ∧
    -- K_{2,3}: x * P_K23_u(x²) has x = 0 plus 2 positive u-roots -> 5 distinct real roots
    (P_K23_u 0 > 0 ∧ P_K23_u 1 < 0 ∧ P_K23_u 6 > 0) ∧
    -- K_{3,3}: 3 positive roots in u = x² -> 6 distinct real roots
    (P_K33_u 0 < 0 ∧ P_K33_u 1 > 0 ∧ P_K33_u 2 < 0 ∧ P_K33_u 8 > 0) ∧
    -- B_2: 3 positive roots in u = x² -> 6 distinct real roots
    (P_B2_u 0 < 0 ∧ P_B2_u 1 > 0 ∧ P_B2_u 2 < 0 ∧ P_B2_u 6 > 0) ∧
    -- B_3: (x² - 1) * P_B3_core_u(x²) has x = ±1 plus 3 positive u-roots -> 8 distinct real roots
    (P_B3_core_u 0 < 0 ∧ P_B3_core_u 1 > 0 ∧ P_B3_core_u 3 < 0 ∧ P_B3_core_u 7 > 0) ∧
    -- Q_3: 4 positive roots in u = x² -> 8 distinct real roots
    (P_Q3_u 0 > 0 ∧ P_Q3_u 1 < 0 ∧ P_Q3_u 2 > 0 ∧ P_Q3_u 5 < 0 ∧ P_Q3_u 8 > 0) := by
  simp [P_C4_u, P_K4_u, P_K23_u, P_K33_u, P_B2_u, P_B3_core_u, P_Q3_u]

end MiraAlbanes
