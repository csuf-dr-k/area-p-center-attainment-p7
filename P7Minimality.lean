import Mathlib

/-!
# A rational, dyadic-square certificate for the p=7 minimum-cardinality problem

All geometry is verified from the rational coordinates below.  The checker
recursively divides [0,1]^2 into four closed dyadic squares.  A leaf is
accepted only when ONE of the fourteen discs contains the whole leaf.
The radius is 1371/5000 and the facility coordinates are integers / 1000.

There is no reliance on Voronoi code or numerical optimisation.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace P7

abbrev ZPoint := ℤ × ℤ
abbrev RPoint := ℝ × ℝ

private def cornerBase : List ZPoint :=
  [(399,148), (811,190), (71,484), (545,565), (979,648),
   (235,871), (735,957)]

private def boundaryBase : List ZPoint :=
  [(811,803), (811,409), (249,113), (387,467), (82,740),
   (749,106), (394,853)]

private def spokeBase : List ZPoint :=
  [(127,764), (133,239), (534,940), (523,542), (514,48),
   (932,749), (906,237)]

private def symmetry (k : ℕ) (p : ZPoint) : ZPoint :=
  match k with
  | 0 => p
  | 1 => (1000 - p.2, p.1)
  | 2 => (1000 - p.1, 1000 - p.2)
  | 3 => (p.2, 1000 - p.1)
  | 4 => (1000 - p.1, p.2)
  | 5 => (1000 - p.2, 1000 - p.1)
  | 6 => (p.1, 1000 - p.2)
  | 7 => (p.2, p.1)
  | _ => p

/-- The sixteen layouts: four rotated corner layouts, eight boundary
    layouts, and four rotated spoke layouts.  Each has seven centres. -/
def layout (i : Fin 16) : List ZPoint :=
  if i.val < 4 then
    cornerBase.map (symmetry i.val)
  else if i.val < 12 then
    boundaryBase.map (symmetry (i.val - 4))
  else
    spokeBase.map (symmetry (i.val - 12))

/-- One coordinate's worst absolute deviation from a facility on a
    scaled dyadic interval [i/s,(i+1)/s].  The coordinates of a
    facility are represented as integers in units of 1/1000. -/
def deviation (s i : ℕ) (c : ℤ) : ℤ :=
  max (abs (1000 * (i : ℤ) - c * (s : ℤ)))
      (abs (1000 * ((i + 1 : ℕ) : ℤ) - c * (s : ℤ)))

/-- A sufficient *integer* condition for a facility to cover the box.
    After multiplying out denominators it is exactly the inequality
    25*(maxDx^2 + maxDy^2) <= 1371^2*s^2. -/
def fits (s i j : ℕ) (c : ZPoint) : Bool :=
  decide (25 * ((deviation s i c.1)^2 + (deviation s j c.2)^2) ≤
    1371^2 * ((s : ℤ)^2))

/-- Does some facility cover the complete dyadic box? -/
def boxOK (cs : List ZPoint) (s i j : ℕ) : Bool :=
  cs.any (fun c => fits s i j c)

/-- Short-circuiting dyadic subdivision.  `fuel=10` suffices for all
    120 layout pairs, and is independently checked below. -/
def checkBox : ℕ → List ZPoint → ℕ → ℕ → ℕ → Bool
  | 0, cs, s, i, j => boxOK cs s i j
  | fuel + 1, cs, s, i, j =>
    boxOK cs s i j ||
      (checkBox fuel cs (2*s) (2*i) (2*j) &&
       checkBox fuel cs (2*s) (2*i+1) (2*j) &&
       checkBox fuel cs (2*s) (2*i) (2*j+1) &&
       checkBox fuel cs (2*s) (2*i+1) (2*j+1))

/-- `inBox` uses scaled coordinates to avoid division. -/
def inBox (s i j : ℕ) (x y : ℝ) : Prop :=
  (i : ℝ) ≤ (s : ℝ)*x ∧ (s : ℝ)*x ≤ (i : ℝ)+1 ∧
  (j : ℝ) ≤ (s : ℝ)*y ∧ (s : ℝ)*y ≤ (j : ℝ)+1

/-- The squared Euclidean covering inequality expressed with integers:
    `covered (x,y) (cx,cy)` is equivalent to
    `(x-cx/1000)^2+(y-cy/1000)^2 <= (1371/5000)^2`. -/
def covered (p : RPoint) (c : ZPoint) : Prop :=
  25 * ((1000*p.1 - (c.1 : ℝ))^2 +
        (1000*p.2 - (c.2 : ℝ))^2) ≤ (1371 : ℝ)^2

/-- A 1D interval estimate, derived only from endpoint distances. -/
private theorem interval_deviation
    (s i : ℕ) (c : ℤ) (x : ℝ)
    (hx0 : (i : ℝ) ≤ (s : ℝ)*x)
    (hx1 : (s : ℝ)*x ≤ (i : ℝ)+1) :
    (1000*(s : ℝ)*x - (c : ℝ)*(s : ℝ))^2 ≤
      (deviation s i c : ℝ)^2 := by
  let a : ℤ := 1000*(i : ℤ)-c*(s : ℤ)
  let b : ℤ := 1000*((i+1 : ℕ) : ℤ)-c*(s : ℤ)
  let m : ℤ := deviation s i c
  have ha : |a| ≤ m := by
    dsimp [a, m, deviation]
    exact le_max_left _ _
  have hb : |b| ≤ m := by
    dsimp [b, m, deviation]
    exact le_max_right _ _
  have hma : -(m : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (abs_le.mp ha).1
  have hmb : (b : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (abs_le.mp hb).2
  have hlow : (a : ℝ) ≤ 1000*(s : ℝ)*x-(c : ℝ)*(s : ℝ) := by
    dsimp [a]
    push_cast
    nlinarith
  have hhigh : 1000*(s : ℝ)*x-(c : ℝ)*(s : ℝ) ≤ (b : ℝ) := by
    dsimp [b]
    push_cast
    nlinarith
  let u : ℝ := 1000*(s : ℝ)*x-(c : ℝ)*(s : ℝ)
  have h1 : 0 ≤ (m : ℝ)-u := by dsimp [u]; linarith
  have h2 : 0 ≤ (m : ℝ)+u := by dsimp [u]; linarith
  have hh := mul_nonneg h1 h2
  dsimp [u] at hh
  nlinarith

/-- One integer box certificate implies continuous Euclidean coverage
    of the entire box, not merely coverage of sampled points. -/
private theorem fits_sound
    (s i j : ℕ) (c : ZPoint) (hs : 0 < s)
    (hf : fits s i j c = true) (x y : ℝ)
    (hbox : inBox s i j x y) : covered (x,y) c := by
  rcases hbox with ⟨hx0,hx1,hy0,hy1⟩
  let dx : ℝ := 1000*x-(c.1 : ℝ)
  let dy : ℝ := 1000*y-(c.2 : ℝ)
  have hx := interval_deviation s i c.1 x hx0 hx1
  have hy := interval_deviation s j c.2 y hy0 hy1
  have hfi : 25 * ((deviation s i c.1)^2 + (deviation s j c.2)^2) ≤
      1371^2 * ((s : ℤ)^2) := by
    apply of_decide_eq_true
    simpa only [fits] using hf
  have hrat : (25 : ℝ) *
      ((deviation s i c.1 : ℝ)^2+(deviation s j c.2 : ℝ)^2) ≤
      (1371 : ℝ)^2*(s : ℝ)^2 := by
    exact_mod_cast hfi
  have hxy : (25 : ℝ)*((s : ℝ)^2*dx^2+(s : ℝ)^2*dy^2) ≤
      (1371 : ℝ)^2*(s : ℝ)^2 := by
    have hx' : ((s : ℝ)*dx)^2 ≤ (deviation s i c.1 : ℝ)^2 := by
      convert hx using 1; dsimp [dx]; ring
    have hy' : ((s : ℝ)*dy)^2 ≤ (deviation s j c.2 : ℝ)^2 := by
      convert hy using 1; dsimp [dy]; ring
    nlinarith [hx', hy', hrat]
  have hsreal : 0 < (s : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hs) _
  have hfinal : (25 : ℝ)*(dx^2+dy^2) ≤ (1371 : ℝ)^2 := by
    by_contra hnot
    have hgt : (1371 : ℝ)^2 < 25*(dx^2+dy^2) := lt_of_not_ge hnot
    have hmul := mul_lt_mul_of_pos_right hgt hsreal
    nlinarith [hxy, hmul]
  simpa [covered, dx, dy] using hfinal

/-- A successful `boxOK` test supplies a concrete facility covering
    every point in that closed box. -/
private theorem boxOK_sound (cs : List ZPoint) (s i j : ℕ)
    (hs : 0 < s) (h : boxOK cs s i j = true) :
    ∀ x y : ℝ, inBox s i j x y →
      ∃ c ∈ cs, covered (x,y) c := by
  obtain ⟨c,hmem,hcert⟩ := (List.any_eq_true.mp h)
  have hf : fits s i j c = true := hcert
  intro x y hbox
  exact ⟨c,hmem,fits_sound s i j c hs hf x y hbox⟩

/-- Exact algebraic justification of subdivision into four children. -/
private theorem children_cover (s i j : ℕ) (x y : ℝ)
    (h : inBox s i j x y) :
    inBox (2*s) (2*i) (2*j) x y ∨
    inBox (2*s) (2*i+1) (2*j) x y ∨
    inBox (2*s) (2*i) (2*j+1) x y ∨
    inBox (2*s) (2*i+1) (2*j+1) x y := by
  rcases h with ⟨hx0,hx1,hy0,hy1⟩
  rcases le_total ((s : ℝ)*x) ((i : ℝ)+1/2) with hx | hx
  · rcases le_total ((s : ℝ)*y) ((j : ℝ)+1/2) with hy | hy
    · left
      dsimp [inBox]
      push_cast
      refine ⟨?_,?_,?_,?_⟩
      all_goals nlinarith
    · right; right; left
      dsimp [inBox]
      push_cast
      refine ⟨?_,?_,?_,?_⟩
      all_goals nlinarith
  · rcases le_total ((s : ℝ)*y) ((j : ℝ)+1/2) with hy | hy
    · right; left
      dsimp [inBox]
      push_cast
      refine ⟨?_,?_,?_,?_⟩
      all_goals nlinarith
    · right; right; right
      dsimp [inBox]
      push_cast
      refine ⟨?_,?_,?_,?_⟩
      all_goals nlinarith

/-- PROVED CORRECTNESS of the executable dyadic verifier. -/
theorem checkBox_sound (fuel : ℕ) (cs : List ZPoint) :
    ∀ s i j : ℕ, 0 < s → checkBox fuel cs s i j = true →
      ∀ x y : ℝ, inBox s i j x y →
      ∃ c ∈ cs, covered (x,y) c := by
  induction fuel with
  | zero =>
    intro s i j hs hc x y hbox
    exact boxOK_sound cs s i j hs hc x y hbox
  | succ fuel ih =>
    intro s i j hs hc x y hbox
    by_cases hlocal : boxOK cs s i j = true
    · exact boxOK_sound cs s i j hs hlocal x y hbox
    · have hfalse : boxOK cs s i j = false := by
        cases hb : boxOK cs s i j with
        | false => rfl
        | true => exact False.elim (hlocal hb)
      have hrest :
          checkBox fuel cs (2*s) (2*i) (2*j) = true ∧
          checkBox fuel cs (2*s) (2*i+1) (2*j) = true ∧
          checkBox fuel cs (2*s) (2*i) (2*j+1) = true ∧
          checkBox fuel cs (2*s) (2*i+1) (2*j+1) = true := by
        simp [checkBox, hfalse, Bool.and_eq_true] at hc
        tauto
      have hs2 : 0 < 2*s := by omega
      rcases children_cover s i j x y hbox with h00 | h10 | h01 | h11
      · exact ih (2*s) (2*i) (2*j) hs2 hrest.1 x y h00
      · exact ih (2*s) (2*i+1) (2*j) hs2 hrest.2.1 x y h10
      · exact ih (2*s) (2*i) (2*j+1) hs2 hrest.2.2.1 x y h01
      · exact ih (2*s) (2*i+1) (2*j+1) hs2 hrest.2.2.2 x y h11

/-- Finite proposition checked by Lean: 16 x 16 ordered pairs, but only
    the 120 indices i<j generate nontrivial dyadic checks. -/
def allPairsCheck : Bool :=
  (List.finRange 16).all (fun i =>
    (List.finRange 16).all (fun j =>
      if i.val < j.val then
        checkBox 10 (layout i ++ layout j) 1 0 0
      else true))

/- All 120 pairwise covering certificates are evaluated
   by Lean's kernel without native-computation axioms. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem certificate : allPairsCheck = true := by
  decide +kernel

/-- Every pair of layouts covers the WHOLE square at radius 1371/5000. -/
theorem two_layouts_cover
    (i j : Fin 16) (hij : i.val < j.val)
    (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ c ∈ layout i ++ layout j, covered (x,y) c := by
  have hi := (List.all_eq_true.mp certificate) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  have hcheck : checkBox 10 (layout i ++ layout j) 1 0 0 = true := by
    simpa [hij] using hj
  apply checkBox_sound 10 (layout i ++ layout j) 1 0 0 (by norm_num) hcheck
  simpa [inBox] using
    (show (0 : ℝ) ≤ x ∧ x ≤ 1 ∧ (0 : ℝ) ≤ y ∧ y ≤ 1 from
      ⟨hx0,hx1,hy0,hy1⟩)

/-- Universality: 15 ARBITRARY demand points in the square are covered by
    seven discs of radius 1371/5000.  No symmetry assumption on demand. -/
theorem every_fifteen_points (V : Finset RPoint)
    (hcard : V.card ≤ 15)
    (hinside : ∀ p ∈ V, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) :
    ∃ i : Fin 16, ∀ p ∈ V, ∃ c ∈ layout i, covered p c := by
  classical
  by_contra hnone
  have hbad : ∀ i : Fin 16,
      ∃ p ∈ V, ∀ c ∈ layout i, ¬covered p c := by
    intro i
    by_contra hno
    apply hnone
    refine ⟨i, ?_⟩
    intro p hp
    by_contra hpbad
    apply hno
    refine ⟨p,hp,?_⟩
    intro c hc hcover
    exact hpbad ⟨c,hc,hcover⟩
  let w : Fin 16 → RPoint := fun i => Classical.choose (hbad i)
  have hw : ∀ i : Fin 16, w i ∈ V ∧
      (∀ c ∈ layout i, ¬covered (w i) c) := by
    intro i
    exact Classical.choose_spec (hbad i)
  have hm : Set.MapsTo w (↑(Finset.univ : Finset (Fin 16))) (↑V) := by
    intro i hi
    exact (hw i).1
  have hs : V.card < (Finset.univ : Finset (Fin 16)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, j, _, hij, hsame⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin 16))) (t := V) (f := w) hs hm
  have hin := hinside (w i) (hw i).1
  rcases hin with ⟨hx0,hx1,hy0,hy1⟩
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · obtain ⟨c,hc,hcov⟩ :=
      two_layouts_cover i j hlt (w i).1 (w i).2 hx0 hx1 hy0 hy1
    rcases List.mem_append.mp hc with ha | hb
    · exact (hw i).2 c ha hcov
    · exact (hw j).2 c hb (by simpa only [hsame] using hcov)
  · have : i = j := Fin.ext heq
    exact hij this
  · obtain ⟨c,hc,hcov⟩ :=
      two_layouts_cover j i hgt (w i).1 (w i).2 hx0 hx1 hy0 hy1
    rcases List.mem_append.mp hc with hb | ha
    · exact (hw j).2 c hb (by simpa only [hsame] using hcov)
    · exact (hw i).2 c ha hcov

/-- Coordinates are Euclidean: the scaled `covered` predicate is the
    usual radius-1371/5000 inequality. -/
theorem covered_iff_distance (p : RPoint) (c : ZPoint) :
    covered p c ↔
    (p.1-(c.1 : ℝ)/1000)^2+(p.2-(c.2 : ℝ)/1000)^2
      ≤ ((1371 : ℝ)/5000)^2 := by
  unfold covered
  constructor
  · intro h
    nlinarith [h]
  · intro h
    nlinarith [h]

/-- Exact strict separation between the rational universal bound and
    the optimal area covering radius. -/
theorem rational_bound_strict :
    (1371 : ℝ)/5000 < (Real.sqrt 7-1)/6 := by
  let q : ℝ := 1 + 6 * ((1371 : ℝ) / 5000)
  have hqpos : 0 ≤ q := by dsimp [q]; norm_num
  have hqsmall : q^2 < 7 := by dsimp [q]; norm_num
  have hroot : (Real.sqrt (7 : ℝ))^2 = 7 :=
    Real.sq_sqrt (by norm_num)
  have hrootpos : 0 ≤ Real.sqrt (7 : ℝ) := Real.sqrt_nonneg 7
  have hlt : q < Real.sqrt (7 : ℝ) := by
    by_contra h
    have hle : Real.sqrt (7 : ℝ) ≤ q := le_of_not_gt h
    have hm : 0 ≤ (q - Real.sqrt 7) * (q + Real.sqrt 7) :=
      mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hqpos hrootpos)
    nlinarith [hm]
  dsimp [q] at hlt
  linarith

/-- All 16 configurations are seven-element lists (facility repetitions
    do not arise, but only length is needed for the covering result). -/
theorem seven_facilities (i : Fin 16) : (layout i).length = 7 := by
  unfold layout
  split_ifs
  all_goals (simp only [List.length_map]; decide)

-- Uncomment for an axiom audit of the entire dependency chain:
-- #print axioms P7.every_fifteen_points

end P7
