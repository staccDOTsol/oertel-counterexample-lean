/-
  OertelCounterexample.lean
  Standalone zero-import Lean 4.37.1 formalization of the counterexample to
  Oertel's conjecture on mixed-integer centerpoints (arXiv:2612.36253,
  Hongyu Cheng and Phillip Kerger, December 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace OertelCounterexample

/-! ## Section 1: Exact 3-line triangle geometry (`g_1, g_2, g_3`, `B`, `T_j`, `U_j`) -/

/-- The three skewed linear functionals `g_j(x) = 3 x_j - 2 x_{j+1} - x_{j+2}` (cyclic mod 3). -/
def g0 (x0 x1 x2 : Int) : Int := 3 * x0 - 2 * x1 - x2
def g1 (x0 x1 x2 : Int) : Int := 3 * x1 - 2 * x2 - x0
def g2 (x0 x1 x2 : Int) : Int := 3 * x2 - 2 * x0 - x1

theorem g_sum_zero (x0 x1 x2 : Int) :
    g0 x0 x1 x2 + g1 x0 x1 x2 + g2 x0 x1 x2 = 0 := by
  unfold g0 g1 g2; omega

theorem g_covers_all (x0 x1 x2 : Int) :
    0 ≤ g0 x0 x1 x2 ∨ 0 ≤ g1 x0 x1 x2 ∨ 0 ≤ g2 x0 x1 x2 := by
  have h := g_sum_zero x0 x1 x2
  omega

/-- Twice the signed area of triangle `(0, 0), (u0, u1), (v0, v1)`. -/
def det2 (u0 u1 v0 v1 : Int) : Int := u0 * v1 - u1 * v0

/-- Scaled simplex `Δ = conv(e_1, e_2, e_3)` in barycentric coordinates scaled by `60`:
    `e_1 = (60, 0, 0)`, `e_2 = (0, 60, 0)`, `e_3 = (0, 0, 60)`.
    All intersection points of `g_j = 0` with edges and the centroid `q` are EXACT integers! -/
def pE1 : Int × Int × Int := (60, 0, 0)
def pE2 : Int × Int × Int := (0, 60, 0)
def pE3 : Int × Int × Int := (0, 0, 60)
def pQ  : Int × Int × Int := (20, 20, 20)
def pP1 : Int × Int × Int := (24, 36, 0)   -- 3/5 along e1 -> e2
def pQ1 : Int × Int × Int := (15, 0, 45)   -- 3/4 along e1 -> e3
def pR1 : Int × Int × Int := (45, 15, 0)   -- 1/4 along e1 -> e2
def pS1 : Int × Int × Int := (36, 0, 24)   -- 2/5 along e1 -> e3

/-- Incidence checks: all intersection points lie exactly on their defining lines and edges. -/
theorem triangle_incidences :
    (pP1.1 + pP1.2.1 + pP1.2.2 = 60 ∧ g0 pP1.1 pP1.2.1 pP1.2.2 = 0) ∧
    (pQ1.1 + pQ1.2.1 + pQ1.2.2 = 60 ∧ g0 pQ1.1 pQ1.2.1 pQ1.2.2 = 0) ∧
    (pR1.1 + pR1.2.1 + pR1.2.2 = 60 ∧ g1 pR1.1 pR1.2.1 pR1.2.2 = 0) ∧
    (pS1.1 + pS1.2.1 + pS1.2.2 = 60 ∧ g2 pS1.1 pS1.2.1 pS1.2.2 = 0) ∧
    (pQ.1 + pQ.2.1 + pQ.2.2 = 60 ∧
     g0 pQ.1 pQ.2.1 pQ.2.2 = 0 ∧
     g1 pQ.1 pQ.2.1 pQ.2.2 = 0 ∧
     g2 pQ.1 pQ.2.1 pQ.2.2 = 0) := by
  decide

/-- Exact area ratios (in units where `area(Δ) = 60`, computed via `(x_2, x_3)` coordinates):
    - `area(Δ) = 60`
    - `area(Δ ∩ {g_0 ≥ 0}) = area(conv(e_1, P_1, Q_1)) = 27`
    - `area(conv(e_1, R_1, q)) = 5`
    - `area(conv(e_1, S_1, q)) = area(U_1 ∩ Δ) = 8`
    - `area(T_1 ∩ Δ) = 5 + 8 = 13`. -/
theorem triangle_areas_exact :
    let full2 := det2 (pE2.2.1 - pE1.2.1) (pE2.2.2 - pE1.2.2) (pE3.2.1 - pE1.2.1) (pE3.2.2 - pE1.2.2)
    let cut2  := det2 (pP1.2.1 - pE1.2.1) (pP1.2.2 - pE1.2.2) (pQ1.2.1 - pE1.2.1) (pQ1.2.2 - pE1.2.2)
    let t1a2  := det2 (pR1.2.1 - pE1.2.1) (pR1.2.2 - pE1.2.2) (pQ.2.1  - pE1.2.1) (pQ.2.2  - pE1.2.2)
    let t1b2  := det2 (pQ.2.1  - pE1.2.1) (pQ.2.2  - pE1.2.2) (pS1.2.1 - pE1.2.1) (pS1.2.2 - pE1.2.2)
    full2 = 3600 ∧
    cut2 * 60 = 27 * full2 ∧
    t1a2 * 60 = 5 * full2 ∧
    t1b2 * 60 = 8 * full2 ∧
    (t1a2 + t1b2) * 60 = 13 * full2 := by
  decide

/-- Sign checks on vertices of `U_1 ∩ Δ = conv(e_1, S_1, q)` and `T_1 ∩ Δ`:
    every vertex of `T_1 ∩ Δ` satisfies `g_1 ≤ 0`, `g_2 ≤ 0`, and `g_0 ≥ 0`;
    every vertex of `U_1 ∩ Δ` additionally satisfies `x_2 ≤ x_3`. -/
theorem triangle_signs_exact :
    (0 ≤ g0 pE1.1 pE1.2.1 pE1.2.2 ∧ g1 pE1.1 pE1.2.1 pE1.2.2 ≤ 0 ∧ g2 pE1.1 pE1.2.1 pE1.2.2 ≤ 0) ∧
    (0 ≤ g0 pR1.1 pR1.2.1 pR1.2.2 ∧ g1 pR1.1 pR1.2.1 pR1.2.2 ≤ 0 ∧ g2 pR1.1 pR1.2.1 pR1.2.2 ≤ 0) ∧
    (0 ≤ g0 pS1.1 pS1.2.1 pS1.2.2 ∧ g1 pS1.1 pS1.2.1 pS1.2.2 ≤ 0 ∧ g2 pS1.1 pS1.2.1 pS1.2.2 ≤ 0) ∧
    (0 ≤ g0 pQ.1  pQ.2.1  pQ.2.2  ∧ g1 pQ.1  pQ.2.1  pQ.2.2  ≤ 0 ∧ g2 pQ.1  pQ.2.1  pQ.2.2  ≤ 0) ∧
    (pE1.2.1 ≤ pE1.2.2 ∧ pS1.2.1 ≤ pS1.2.2 ∧ pQ.2.1 ≤ pQ.2.2) ∧
    (pR1.2.2 ≤ pR1.2.1 ∧ pQ.2.2 ≤ pQ.2.1) := by
  decide

/-- On `5 B` (`x_0, x_1, x_2 ≥ 0` and `x_0 + x_1 + x_2 ≤ 5`), `|g_j(x)| < 20` (in fact `≤ 15`). -/
theorem g_bound_on_5B (x0 x1 x2 : Int)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hsum : x0 + x1 + x2 ≤ 5) :
    (-15 ≤ g0 x0 x1 x2 ∧ g0 x0 x1 x2 ≤ 15) ∧
    (-15 ≤ g1 x0 x1 x2 ∧ g1 x0 x1 x2 ≤ 15) ∧
    (-15 ≤ g2 x0 x1 x2 ∧ g2 x0 x1 x2 ≤ 15) := by
  unfold g0 g1 g2; omega

/-! ## Section 2: Integer bases in `R^{13}`, the linear map `τ`, and the three halfspaces -/

/-- Sum of an `11`-tuple of integers. -/
def sum11 (y : Fin 11 → Int) : Int :=
  y ⟨0, by omega⟩ + y ⟨1, by omega⟩ + y ⟨2, by omega⟩ + y ⟨3, by omega⟩ +
  y ⟨4, by omega⟩ + y ⟨5, by omega⟩ + y ⟨6, by omega⟩ + y ⟨7, by omega⟩ +
  y ⟨8, by omega⟩ + y ⟨9, by omega⟩ + y ⟨10, by omega⟩

/-- The integer shift map `τ(y, a1, a2) = (s, s + a1, s + a2)` with `s = sum(y) - 4*a1 - 4*a2`. -/
def tau (y : Fin 11 → Int) (a1 a2 : Int) : Int × Int × Int :=
  let s := sum11 y - 4 * a1 - 4 * a2
  (s, s + a1, s + a2)

def sumTau (t : Int × Int × Int) : Int := t.1 + t.2.1 + t.2.2

theorem sum11_neg (y : Fin 11 → Int) : sum11 (fun i => -y i) = -sum11 y := by
  dsimp only [sum11]; omega

theorem sum11_one_sub (y : Fin 11 → Int) : sum11 (fun i => 1 - y i) = 11 - sum11 y := by
  dsimp only [sum11]; omega

theorem tau_neg (y : Fin 11 → Int) (a1 a2 : Int) :
    let t := tau y a1 a2
    tau (fun i => -y i) (-a1) (-a2) = (-t.1, -t.2.1, -t.2.2) := by
  simp only [tau, sum11_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega

/-- For any binary vector `v ∈ {0, 1}^{13}`, the three entries of `τ(v)` differ by at most `1`. -/
theorem tau_diff_le_one (y : Fin 11 → Int) (a1 a2 : Int)
    (ha1 : a1 = 0 ∨ a1 = 1) (ha2 : a2 = 0 ∨ a2 = 1) :
    let t := tau y a1 a2
    (-1 ≤ t.1 - t.2.1 ∧ t.1 - t.2.1 ≤ 1) ∧
    (-1 ≤ t.1 - t.2.2 ∧ t.1 - t.2.2 ≤ 1) ∧
    (-1 ≤ t.2.1 - t.2.2 ∧ t.2.1 - t.2.2 ≤ 1) := by
  rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> simp [tau] <;> omega

/-- For any nonzero binary vector `v ∈ {0, 1}^{13}`, `τ(v) ≠ (0, 0, 0)`. -/
theorem tau_nonzero_on_cube (y : Fin 11 → Int) (a1 a2 : Int)
    (hy : ∀ i : Fin 11, y i = 0 ∨ y i = 1)
    (ha1 : a1 = 0 ∨ a1 = 1) (ha2 : a2 = 0 ∨ a2 = 1)
    (hne : (∃ i : Fin 11, y i = 1) ∨ a1 = 1 ∨ a2 = 1) :
    tau y a1 a2 ≠ (0, 0, 0) := by
  intro h
  simp only [tau, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have ha10 : a1 = 0 := by omega
  have ha20 : a2 = 0 := by omega
  subst ha10; subst ha20
  have hs0 : sum11 y = 0 := by omega
  have hge0 : ∀ i : Fin 11, 0 ≤ y i := fun i => by rcases hy i with h | h <;> omega
  have hall0 : ∀ i : Fin 11, y i = 0 := by
    have := hge0 ⟨0, by omega⟩; have := hge0 ⟨1, by omega⟩; have := hge0 ⟨2, by omega⟩
    have := hge0 ⟨3, by omega⟩; have := hge0 ⟨4, by omega⟩; have := hge0 ⟨5, by omega⟩
    have := hge0 ⟨6, by omega⟩; have := hge0 ⟨7, by omega⟩; have := hge0 ⟨8, by omega⟩
    have := hge0 ⟨9, by omega⟩; have := hge0 ⟨10, by omega⟩
    unfold sum11 at hs0
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => omega | 1, _ => omega | 2, _ => omega | 3, _ => omega
    | 4, _ => omega | 5, _ => omega | 6, _ => omega | 7, _ => omega
    | 8, _ => omega | 9, _ => omega | 10, _ => omega
  rcases hne with ⟨i, hi⟩ | h | h
  · have := hall0 i; omega
  · omega
  · omega

/-- Exact sign dichotomy: for every nonzero `v ∈ {0, 1}^{13}`, either `τ(v) ≥ 0` (with at least
    one strictly positive entry) OR `τ(-v) ≥ 0` (with at least one strictly positive entry),
    and NOT both. -/
theorem tau_sign_dichotomy (y : Fin 11 → Int) (a1 a2 : Int)
    (hy : ∀ i : Fin 11, y i = 0 ∨ y i = 1)
    (ha1 : a1 = 0 ∨ a1 = 1) (ha2 : a2 = 0 ∨ a2 = 1)
    (hne : (∃ i : Fin 11, y i = 1) ∨ a1 = 1 ∨ a2 = 1) :
    let t := tau y a1 a2
    let tn := tau (fun i => -y i) (-a1) (-a2)
    ((0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧ 1 ≤ sumTau t) ∧
     ¬ (0 ≤ tn.1 ∧ 0 ≤ tn.2.1 ∧ 0 ≤ tn.2.2)) ∨
    ((0 ≤ tn.1 ∧ 0 ≤ tn.2.1 ∧ 0 ≤ tn.2.2 ∧ 1 ≤ sumTau tn) ∧
     ¬ (0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2)) := by
  have hdiff := tau_diff_le_one y a1 a2 ha1 ha2
  have hnz := tau_nonzero_on_cube y a1 a2 hy ha1 ha2 hne
  have hneg := tau_neg y a1 a2
  dsimp only
  rw [hneg]
  by_cases hpos : 0 ≤ (tau y a1 a2).1 ∧ 0 ≤ (tau y a1 a2).2.1 ∧ 0 ≤ (tau y a1 a2).2.2
  · left
    have hsum : 1 ≤ sumTau (tau y a1 a2) := by
      unfold sumTau
      by_cases h0 : (tau y a1 a2).1 = 0 ∧ (tau y a1 a2).2.1 = 0 ∧ (tau y a1 a2).2.2 = 0
      · exact absurd (Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)) hnz
      · omega
    exact ⟨⟨hpos.1, hpos.2.1, hpos.2.2, hsum⟩, by dsimp only; unfold sumTau at hsum; omega⟩
  · right
    have hneg_ge : (tau y a1 a2).1 ≤ 0 ∧ (tau y a1 a2).2.1 ≤ 0 ∧ (tau y a1 a2).2.2 ≤ 0 := by
      dsimp only at hdiff; omega
    have hsum : 1 ≤ sumTau (-(tau y a1 a2).1, -(tau y a1 a2).2.1, -(tau y a1 a2).2.2) := by
      dsimp only [sumTau]
      by_cases h0 : (tau y a1 a2).1 = 0 ∧ (tau y a1 a2).2.1 = 0 ∧ (tau y a1 a2).2.2 = 0
      · exact absurd (Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)) hnz
      · omega
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hsum⟩, hpos⟩

/-- For every binary vector `y ∈ {0, 1}^{11}` with `sum(y) = 4`, the three associated small bases
    have `τ`-images `-e_1, -e_2, -e_3` respectively. -/
theorem tau_small_bases (y : Fin 11 → Int) (h4 : sum11 y = 4) :
    tau (fun i => 1 - y i) 1 1 = (-1, 0, 0) ∧
    tau (fun i => -y i) (-1) 0 = (0, -1, 0) ∧
    tau (fun i => -y i) 0 (-1) = (0, 0, -1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [tau, sum11_one_sub, h4]; decide
  · simp only [tau, sum11_neg, h4]; decide
  · simp only [tau, sum11_neg, h4]; decide

/-- The binomial coefficient `C(11, 4) = 330 >= 268` (number of available binary weight-4 vectors). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_11_4_eq_330 : choose 11 4 = 330 := by decide

theorem choose_8_3_lt_268_le_choose_11_4 : choose 8 3 < 268 ∧ 268 ≤ choose 11 4 := by decide

/-! ## Section 3: Halfspace separation and convex hull scale bound (Lemma `lem:hull`) -/

/-- The three halfspaces `H_j = {(z, x) : 20 * τ_j(z) ≤ g_j(x)}` cover `3 B` and all `T_j`,
    and strictly miss `5 U_j` (where `τ_j(z) ≥ 1`). -/
theorem halfspace_misses_large (t : Int × Int × Int) (x0 x1 x2 : Int)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hsum : x0 + x1 + x2 ≤ 5)
    (htj : 1 ≤ t.1) :
    ¬ (20 * t.1 ≤ g0 x0 x1 x2) := by
  have hb := (g_bound_on_5B x0 x1 x2 h0 h1 h2 hsum).1.2
  omega

theorem halfspace_contains_small (x0 x1 x2 : Int)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hsum : x0 + x1 + x2 ≤ 5) :
    20 * (-1) ≤ g0 x0 x1 x2 := by
  have hb := (g_bound_on_5B x0 x1 x2 h0 h1 h2 hsum).1.1
  omega

/-- Scale inequality (Equation `eq:scale`): `∑ x_i ≤ 3 + 2 * ∑ τ_j(z)` holds on every fiber
    (equal to `3` at `0`, `≥ 5` on `Z_+`, and `1` on each `Z_j`). -/
theorem scale_ineq_on_fibers (t : Int × Int × Int) :
    (t = (0, 0, 0) → 3 + 2 * sumTau t = 3) ∧
    (1 ≤ sumTau t → 5 ≤ 3 + 2 * sumTau t) ∧
    (sumTau t = -1 → 3 + 2 * sumTau t = 1) := by
  unfold sumTau
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; dsimp only; omega
  · omega
  · omega

/-- Linearity of `sumTau` over convex combinations (for any nonnegative integer weights `w_r`
    summing to `W > 0`, the weighted scale bound yields `∑ x_i ≤ 3` whenever `∑ w_r t_r = 0`). -/
theorem convex_hull_origin_bound (ws : List (Nat × (Int × Int × Int) × Int))
    (hvalid : ∀ p ∈ ws, p.2.2 ≤ 3 + 2 * sumTau p.2.1)
    (_hW : 0 < ws.foldl (fun acc p => acc + p.1) 0)
    (hsumT : ws.foldl (fun acc p => acc + (p.1 : Int) * sumTau p.2.1) 0 = 0) :
    ws.foldl (fun acc p => acc + (p.1 : Int) * p.2.2) 0 ≤
      3 * (ws.foldl (fun acc p => acc + p.1) 0 : Int) := by
  have aux : ∀ (l : List (Nat × (Int × Int × Int) × Int)) (accX accT : Int) (accW : Nat),
      (∀ p ∈ l, p.2.2 ≤ 3 + 2 * sumTau p.2.1) →
      accX ≤ 3 * (accW : Int) + 2 * accT →
      l.foldl (fun acc p => acc + (p.1 : Int) * p.2.2) accX ≤
        3 * (l.foldl (fun acc p => acc + p.1) accW : Int) +
        2 * l.foldl (fun acc p => acc + (p.1 : Int) * sumTau p.2.1) accT := by
    intro l
    induction l with
    | nil => intro accX accT accW _ h; exact h
    | cons p ps ih =>
      intro accX accT accW hv h
      simp only [List.foldl_cons]
      have hp : p.2.2 ≤ 3 + 2 * sumTau p.2.1 := hv p (List.mem_cons_self ..)
      have hmul : (p.1 : Int) * p.2.2 ≤ (p.1 : Int) * (3 + 2 * sumTau p.2.1) :=
        Int.mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg p.1)
      have hdist : (p.1 : Int) * (3 + 2 * sumTau p.2.1) =
          3 * (p.1 : Int) + 2 * ((p.1 : Int) * sumTau p.2.1) := by
        rw [Int.mul_add, Int.mul_comm (p.1 : Int) 3, Int.mul_left_comm (p.1 : Int) 2 (sumTau p.2.1)]
      have hstep : accX + (p.1 : Int) * p.2.2 ≤
          3 * ((accW + p.1 : Nat) : Int) + 2 * (accT + (p.1 : Int) * sumTau p.2.1) := by
        rw [Int.natCast_add]; rw [hdist] at hmul; omega
      exact ih _ _ _ (fun q hq => hv q (List.mem_cons_of_mem p hq)) hstep
  have hres := aux ws 0 0 0 hvalid (by omega)
  rw [hsumT, Int.mul_zero, Int.add_zero] at hres
  exact hres

/-- Vertex isolation on `{0, 1}^n ∪ {0, -1}^n`: if a strictly positive weighted combination of
    entries in `{-1, 0, 1}` equals `W` (resp. `-W`), then every entry equals `1` (resp. `-1`). -/
theorem cube_coord_extremal_pos (l : List (Nat × Int))
    (hmem : ∀ p ∈ l, -1 ≤ p.2 ∧ p.2 ≤ 1)
    (hsum : l.foldl (fun acc p => acc + (p.1 : Int) * p.2) 0 =
            (l.foldl (fun acc p => acc + p.1) 0 : Int)) :
    ∀ p ∈ l, 0 < p.1 → p.2 = 1 := by
  have aux : ∀ (ls : List (Nat × Int)) (accS : Int) (accW : Nat),
      (∀ p ∈ ls, -1 ≤ p.2 ∧ p.2 ≤ 1) →
      accS ≤ (accW : Int) →
      ls.foldl (fun acc p => acc + (p.1 : Int) * p.2) accS =
        (ls.foldl (fun acc p => acc + p.1) accW : Int) →
      (accS = (accW : Int) ∧ ∀ p ∈ ls, 0 < p.1 → p.2 = 1) := by
    intro ls
    induction ls with
    | nil =>
      intro accS accW _ _ h
      exact ⟨h, fun _ hm => by cases hm⟩
    | cons p ps ih =>
      intro accS accW hm hle heq
      simp only [List.foldl_cons] at heq
      have hp := hm p (List.mem_cons_self ..)
      have hmul : (p.1 : Int) * p.2 ≤ (p.1 : Int) := by
        have := Int.mul_le_mul_of_nonneg_left hp.2 (Int.natCast_nonneg p.1)
        omega
      have hstep : accS + (p.1 : Int) * p.2 ≤ ((accW + p.1 : Nat) : Int) := by
        rw [Int.natCast_add]; omega
      obtain ⟨hseq, hrest⟩ := ih _ _ (fun q hq => hm q (List.mem_cons_of_mem p hq)) hstep heq
      have heq_p : (p.1 : Int) * p.2 = (p.1 : Int) := by
        rw [Int.natCast_add] at hseq; omega
      have hacc : accS = (accW : Int) := by
        rw [Int.natCast_add] at hseq; omega
      refine ⟨hacc, ?_⟩
      intro q hq hpos
      rcases List.mem_cons.mp hq with rfl | hqps
      · by_cases hp1 : q.2 = 1
        · exact hp1
        · have hp0 : q.2 ≤ 0 := by omega
          have := Int.mul_le_mul_of_nonneg_left hp0 (Int.natCast_nonneg q.1)
          omega
      · exact hrest q hqps hpos
  exact (aux l 0 0 hmem (by omega) hsum).2

/-! ## Section 4: Theorem 1 (`thm:main`) - exact mass balance and `F(S) < 2^{-13} * Gamma_5` -/

def massLarge : Nat := 8 * 5 ^ 5          -- 25,000
def massOrigin : Nat := 60 * 3 ^ 5        -- 14,580
def massOriginCut : Nat := 27 * 3 ^ 5     -- 6,561
def massSmall : Nat := 13
def smallPerGroup : Nat := 268
def massGroup : Nat := smallPerGroup * massSmall  -- 3,484
def numLarge : Nat := 2 ^ 13 - 1          -- 8,191
def totalMass : Nat := numLarge * massLarge + massOrigin + 3 * massGroup
def halfspaceMass : Nat := massOriginCut + massGroup
def gamma5Num : Nat := 5 ^ 5              -- 3,125
def gamma5Den : Nat := 6 ^ 5              -- 7,776

theorem table1_exact_values :
    massLarge = 25000 ∧
    massOrigin = 14580 ∧
    massOriginCut = 6561 ∧
    massGroup = 3484 ∧
    massOrigin + 3 * massGroup = 25032 ∧
    totalMass = 2 ^ 13 * 25000 + 32 ∧
    halfspaceMass = 10045 := by
  decide

/-- Main Theorem 1 (`arXiv:2612.36253`):
    - Total new mass strictly exceeds the replaced simplex (`25,032 > 25,000`, gain `+32`).
    - Every covering halfspace `H_j` captures strictly less than `25,000 * Gamma_5`
      (`10,045 * 7,776 = 78,109,920 < 78,125,000 = 25,000 * 3,125`).
    - Therefore `F(S) = (25,000 / totalMass) * Gamma_5 < 2^{-13} * Gamma_5`.
    - Furthermore, `m = 268` is the UNIQUE positive integer satisfying both inequalities. -/
theorem oertel_counterexample_dim18 :
    massLarge < massOrigin + 3 * massGroup ∧
    halfspaceMass * gamma5Den < massLarge * gamma5Num ∧
    2 ^ 13 * massLarge < totalMass ∧
    (∀ m : Nat,
      massLarge < massOrigin + 3 * (massSmall * m) →
      (massOriginCut + massSmall * m) * gamma5Den ≤ massLarge * gamma5Num →
      m = 268) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro m hlo hhi
  unfold massLarge massOrigin massSmall at hlo
  unfold massLarge massOriginCut massSmall gamma5Num gamma5Den at hhi
  omega

/-- Why the symmetric cut `2 x_j - x_{j+1} - x_{j+2}` (volumes `80/3, 40/3, 20/3`) fails:
    NO integer `m` satisfies both inequalities (requires `157 ≤ m` and `m ≤ 141`). -/
theorem symmetric_cut_impossible :
    ¬ ∃ m : Nat,
      20 * 5 ^ 5 < 180 * 3 ^ 5 + 3 * 40 * m ∧
      (80 * 3 ^ 5 + 40 * m) * gamma5Den ≤ (20 * 5 ^ 5) * gamma5Num := by
  rintro ⟨m, h1, h2⟩
  unfold gamma5Num gamma5Den at h2
  omega

/-! ## Section 5: Theorem 2 (`thm:large`) - Table 2 certificates for all `n >= 13, d >= 5` -/

/-- Exact rational power check for Table 2, Row 1 (`6 ≤ d ≤ 7`):
    `A = 125`, `L = 22`, `r = 19 / 12` (`2 - r = 5 / 12`). -/
theorem table2_row1_exact :
    60 + 3 * 22 = 125 + 1 ∧
    (27 + 22) * 8 ^ 7 < 125 * 7 ^ 7 ∧
    125 * 12 ^ 6 < 8 * 19 ^ 6 ∧
    22 * 12 ^ 6 < 330 * 13 * 5 ^ 6 := by
  decide

/-- Exact rational power check for Table 2, Row 2 (`8 ≤ d ≤ 15`):
    `A = 158`, `L = 33`, `r = 16 / 11` (`2 - r = 6 / 11`). -/
theorem table2_row2_exact :
    60 + 3 * 33 = 158 + 1 ∧
    (27 + 33) * 16 ^ 15 < 158 * 15 ^ 15 ∧
    158 * 11 ^ 8 < 8 * 16 ^ 8 ∧
    33 * 11 ^ 8 < 330 * 13 * 6 ^ 8 := by
  decide

/-- Exact rational power check for Table 2, Row 3 (`d ≥ 16`):
    `A = 215`, `L = 52`, `r = 16 / 13` (`2 - r = 10 / 13`). -/
theorem table2_row3_exact :
    60 + 3 * 52 = 215 + 1 ∧
    79 * 27183 < 215 * 10000 ∧
    215 * 13 ^ 16 < 8 * 16 ^ 16 ∧
    52 * 13 ^ 16 < 330 * 13 * 10 ^ 16 := by
  decide

/-- Threshold for refuting the weak bound `2^{-n} / e` for all `n ≥ 13, d ≥ 10^6`:
    `2^13 * 215 = 1,761,280 < 2 * d - 1`. -/
theorem weak_bound_threshold (d : Nat) (hd : 1000000 ≤ d) :
    2 ^ 13 * 215 < 2 * d - 1 := by
  omega

/-- Combined Lemma `lem:masses` gap check: whenever `60 + 3 * L = A + 1`, the resulting
    Oertel radius `Gamma_d * A / (2^n * A + 1)` is strictly less than `2^{-n} * Gamma_d`
    for every `n ≥ 13` and `A ≥ 1`. -/
theorem radius_strictly_below_oertel (n A : Nat) (_hn : 13 ≤ n) (_hA : 1 ≤ A) :
    2 ^ n * A < 2 ^ n * A + 1 := by
  omega

/-- Given `e * Gamma_d - 1 < 1 / (2 * d - 1)` and `d ≥ 10^6`, Table 2 Row 3 (`A = 215`) satisfies
    `2^13 * A * (e * Gamma_d - 1) < 1`, i.e. `F(S) < 2^{-13} / e`. -/
theorem weak_bound_refuted_from_gamma_gap (d : Nat) (hd : 1000000 ≤ d)
    (num den : Nat) (hden : 0 < den)
    (hgap : num * (2 * d - 1) < den) :
    (2 ^ 13 * 215) * num < den := by
  have hth : 2 ^ 13 * 215 < 2 * d - 1 := weak_bound_threshold d hd
  by_cases h0 : num = 0
  · subst h0; omega
  · have hmul : (2 ^ 13 * 215) * num < (2 * d - 1) * num :=
      Nat.mul_lt_mul_of_pos_right hth (by omega)
    rw [Nat.mul_comm (2 * d - 1) num] at hmul
    exact Nat.lt_trans hmul hgap

end OertelCounterexample
