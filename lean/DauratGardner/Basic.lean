/-
  Daurat-Gardner Problem 1.46: Formal Init-Only Proof of Non-Additivity
  Author: Lluis Eriksson
  Lean 4.36.0 (Init-only, zero Mathlib, zero sorry/admit/native_decide).
-/

namespace DauratGardner

/-! ## Section 1: Minimal Init-only Ordered Additive Commutative Group -/

class OrderedAddCommGroup (G : Type) where
  zero : G
  add : G → G → G
  le : G → G → Prop
  lt : G → G → Prop
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  le_refl : ∀ a : G, le a a
  le_trans : ∀ a b c : G, le a b → le b c → le a c
  le_of_lt : ∀ a b : G, lt a b → le a b
  lt_irrefl : ∀ a : G, ¬ lt a a
  lt_of_lt_of_le : ∀ a b c : G, lt a b → le b c → lt a c
  add_le_add : ∀ a b c d : G, le a b → le c d → le (add a c) (add b d)
  add_lt_add_left : ∀ a b c d : G, lt a b → le c d → lt (add a c) (add b d)

instance : OrderedAddCommGroup Int where
  zero := 0
  add := fun a b => a + b
  le := Int.le
  lt := Int.lt
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_of_lt := fun _ _ => Int.le_of_lt
  lt_irrefl := Int.lt_irrefl
  lt_of_lt_of_le := fun _ _ _ => Int.lt_of_lt_of_le
  add_le_add := fun _ _ _ _ h1 h2 => Int.add_le_add h1 h2
  add_lt_add_left := fun _ _ _ _ h1 h2 => Int.add_lt_add_of_lt_of_le h1 h2

/-! ## Section 2: Init-only Permutations and Group List Sums -/

inductive Perm {α : Type} : List α → List α → Prop
  | nil : Perm [] []
  | cons (x : α) {xs ys : List α} : Perm xs ys → Perm (x :: xs) (x :: ys)
  | swap (x y : α) (xs : List α) : Perm (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List α} : Perm xs ys → Perm ys zs → Perm xs zs

namespace Perm

theorem refl {α : Type} : ∀ (xs : List α), Perm xs xs
  | [] => .nil
  | x :: xs => .cons x (refl xs)

theorem symm {α : Type} {xs ys : List α} (h : Perm xs ys) : Perm ys xs := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y xs => exact .swap y x xs
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem append_left {α : Type} (zs : List α) {xs ys : List α} (h : Perm xs ys) :
    Perm (zs ++ xs) (zs ++ ys) := by
  induction zs with
  | nil => exact h
  | cons z zs ih => exact .cons z ih

theorem append_right {α : Type} {xs ys : List α} (zs : List α) (h : Perm xs ys) :
    Perm (xs ++ zs) (ys ++ zs) := by
  induction h with
  | nil => exact refl zs
  | cons x _ ih => exact .cons x ih
  | swap x y xs => exact .swap x y (xs ++ zs)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem append {α : Type} {xs₁ ys₁ xs₂ ys₂ : List α}
    (h1 : Perm xs₁ ys₁) (h2 : Perm xs₂ ys₂) : Perm (xs₁ ++ xs₂) (ys₁ ++ ys₂) :=
  .trans (append_right xs₂ h1) (append_left ys₁ h2)

theorem cons_append {α : Type} (x : α) (xs ys : List α) :
    Perm (x :: (xs ++ ys)) (xs ++ x :: ys) := by
  induction xs with
  | nil => exact refl (x :: ys)
  | cons z zs ih =>
    exact .trans (.swap x z (zs ++ ys)) (.cons z ih)

theorem append_comm {α : Type} (xs ys : List α) : Perm (xs ++ ys) (ys ++ xs) := by
  induction xs with
  | nil =>
    rw [List.nil_append, List.append_nil]
    exact refl ys
  | cons x xs ih =>
    exact .trans (.cons x ih) (cons_append x ys xs)

theorem reverse_perm {α : Type} (xs : List α) : Perm xs.reverse xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.reverse_cons]
    exact .trans (append_comm xs.reverse [x]) (.cons x ih)

theorem map {α β : Type} (f : α → β) {xs ys : List α} (h : Perm xs ys) :
    Perm (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (f x) ih
  | swap x y xs => exact .swap (f x) (f y) (xs.map f)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem of_eq {α : Type} {xs ys : List α} (h : xs = ys) : Perm xs ys := by
  subst h; exact refl xs

end Perm

section GroupSums

variable {G : Type} [OrderedAddCommGroup G]

def listSum : List G → G
  | [] => OrderedAddCommGroup.zero
  | x :: xs => OrderedAddCommGroup.add x (listSum xs)

theorem listSum_append (xs ys : List G) :
    listSum (xs ++ ys) = OrderedAddCommGroup.add (listSum xs) (listSum ys) := by
  induction xs with
  | nil => simp [listSum, OrderedAddCommGroup.zero_add]
  | cons x xs ih => simp [listSum, ih, OrderedAddCommGroup.add_assoc]

theorem listSum_perm {xs ys : List G} (h : Perm xs ys) : listSum xs = listSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listSum, ih]
  | swap x y xs =>
    simp only [listSum]
    rw [← OrderedAddCommGroup.add_assoc, OrderedAddCommGroup.add_comm x y,
        OrderedAddCommGroup.add_assoc]
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem listSum_map_add {α : Type} (f g : α → G) (xs : List α) :
    listSum (xs.map (fun x => OrderedAddCommGroup.add (f x) (g x))) =
      OrderedAddCommGroup.add (listSum (xs.map f)) (listSum (xs.map g)) := by
  induction xs with
  | nil =>
    simp [listSum, OrderedAddCommGroup.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    rw [OrderedAddCommGroup.add_assoc,
        ← OrderedAddCommGroup.add_assoc (g x) (listSum (xs.map f)) (listSum (xs.map g)),
        OrderedAddCommGroup.add_comm (g x) (listSum (xs.map f)),
        OrderedAddCommGroup.add_assoc (listSum (xs.map f)) (g x) (listSum (xs.map g)),
        ← OrderedAddCommGroup.add_assoc]

theorem listSum_nonneg : ∀ (xs : List G),
    (∀ x ∈ xs, OrderedAddCommGroup.le OrderedAddCommGroup.zero x) →
    OrderedAddCommGroup.le OrderedAddCommGroup.zero (listSum xs)
  | [], _ => OrderedAddCommGroup.le_refl _
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs := listSum_nonneg xs (fun y hy => h y (by simp [hy]))
    have hsum := OrderedAddCommGroup.add_le_add _ _ _ _ hx hxs
    rw [OrderedAddCommGroup.zero_add] at hsum
    exact hsum

theorem listSum_lt_zero : ∀ (xs : List G), xs ≠ [] →
    (∀ x ∈ xs, OrderedAddCommGroup.lt x OrderedAddCommGroup.zero) →
    OrderedAddCommGroup.lt (listSum xs) OrderedAddCommGroup.zero
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, h => by
    have hx := h x (by simp)
    have h0 : listSum [x] = x := by
      simp only [listSum]
      rw [OrderedAddCommGroup.add_comm, OrderedAddCommGroup.zero_add]
    rw [h0]
    exact hx
  | x :: y :: xs, _, h => by
    have hx := h x (by simp)
    have htail := listSum_lt_zero (y :: xs) (by simp) (fun z hz => h z (by simp [hz]))
    have hle := OrderedAddCommGroup.le_of_lt _ _ htail
    have hsum := OrderedAddCommGroup.add_lt_add_left _ _ _ _ hx hle
    rw [OrderedAddCommGroup.zero_add] at hsum
    exact hsum

/-- Ridge sum of four arbitrary functions along four linear projections. -/
def ridgeSum4 {P : Type} (p1 p2 p3 p4 : P → Int) (f1 f2 f3 f4 : Int → G) (x : P) : G :=
  OrderedAddCommGroup.add
    (OrderedAddCommGroup.add (f1 (p1 x)) (f2 (p2 x)))
    (OrderedAddCommGroup.add (f3 (p3 x)) (f4 (p4 x)))

private theorem listSum_map_comp {P : Type} (A B : List P) (p : P → Int) (f : Int → G)
    (h : Perm (A.map p) (B.map p)) :
    listSum (A.map (fun x => f (p x))) = listSum (B.map (fun x => f (p x))) := by
  have hA : A.map (fun x => f (p x)) = (A.map p).map f := by
    rw [List.map_map]; rfl
  have hB : B.map (fun x => f (p x)) = (B.map p).map f := by
    rw [List.map_map]; rfl
  rw [hA, hB]
  exact listSum_perm (Perm.map f h)

/-- General Switching Obstruction Lemma:
    If two nonempty finite point lists A, B have identical projection multisets
    (up to permutation) along four directions p1..p4, then NO four arbitrary
    functions f1..f4 into ANY ordered additive commutative group G can satisfy
    ridgeSum4 >= 0 on A and ridgeSum4 < 0 on B. -/
theorem switching_obstruction {P : Type} (A B : List P)
    (p1 p2 p3 p4 : P → Int)
    (hBne : B ≠ [])
    (h1 : Perm (A.map p1) (B.map p1))
    (h2 : Perm (A.map p2) (B.map p2))
    (h3 : Perm (A.map p3) (B.map p3))
    (h4 : Perm (A.map p4) (B.map p4))
    (f1 f2 f3 f4 : Int → G)
    (hA : ∀ a ∈ A, OrderedAddCommGroup.le OrderedAddCommGroup.zero (ridgeSum4 p1 p2 p3 p4 f1 f2 f3 f4 a))
    (hB : ∀ b ∈ B, OrderedAddCommGroup.lt (ridgeSum4 p1 p2 p3 p4 f1 f2 f3 f4 b) OrderedAddCommGroup.zero) :
    False := by
  have hs1 := listSum_map_comp A B p1 f1 h1
  have hs2 := listSum_map_comp A B p2 f2 h2
  have hs3 := listSum_map_comp A B p3 f3 h3
  have hs4 := listSum_map_comp A B p4 f4 h4
  have heq : listSum (A.map (ridgeSum4 p1 p2 p3 p4 f1 f2 f3 f4)) =
      listSum (B.map (ridgeSum4 p1 p2 p3 p4 f1 f2 f3 f4)) := by
    unfold ridgeSum4
    rw [listSum_map_add, listSum_map_add, listSum_map_add,
        listSum_map_add, listSum_map_add, listSum_map_add,
        hs1, hs2, hs3, hs4]
  have hge : OrderedAddCommGroup.le OrderedAddCommGroup.zero
      (listSum (A.map (ridgeSum4 p1 p2 p3 p4 f1 f2 f3 f4))) := by
    apply listSum_nonneg
    intro y hy
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact hA a ha
  have hlt : OrderedAddCommGroup.lt
      (listSum (B.map (ridgeSum4 p1 p2 p3 p4 f1 f2 f3 f4))) OrderedAddCommGroup.zero := by
    apply listSum_lt_zero
    · intro hnil
      exact hBne (List.map_eq_nil_iff.mp hnil)
    · intro y hy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hB b hb
  rw [← heq] at hlt
  exact OrderedAddCommGroup.lt_irrefl _ (OrderedAddCommGroup.lt_of_lt_of_le _ _ _ hlt hge)

end GroupSums

/-! ## Section 3: Explicit Permutation Checker for Concrete Lists -/

def insertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertInt x ys

def sortInt : List Int → List Int
  | [] => []
  | x :: xs => insertInt x (sortInt xs)

theorem perm_insertInt (x : Int) (ys : List Int) : Perm (x :: ys) (insertInt x ys) := by
  induction ys with
  | nil => exact Perm.refl [x]
  | cons y ys ih =>
    unfold insertInt
    split
    · exact Perm.refl (x :: y :: ys)
    · exact Perm.trans (Perm.swap x y ys) (Perm.cons y ih)

theorem perm_sortInt (xs : List Int) : Perm xs (sortInt xs) := by
  induction xs with
  | nil => exact Perm.nil
  | cons x xs ih =>
    exact Perm.trans (Perm.cons x ih) (perm_insertInt x (sortInt xs))

theorem perm_of_sortInt_eq {xs ys : List Int} (h : sortInt xs = sortInt ys) : Perm xs ys :=
  Perm.trans (perm_sortInt xs) (Perm.trans (Perm.of_eq h) (Perm.symm (perm_sortInt ys)))

/-! ## Section 4: Theorem 1 -- Direct Refutation of Daurat-Gardner Problem 1.46 -/

def A_dg : List (Int × Int) :=
  [(-5, 3), (-4, -1), (-3, -5), (-1, 4), (1, -4), (3, 5), (4, 1), (5, -3)]

def B_dg : List (Int × Int) :=
  [(-5, 1), (-4, -3), (-3, 4), (-1, -5), (1, 5), (3, -4), (4, 3), (5, -1)]

def proj1 (p : Int × Int) : Int := p.1
def proj2 (p : Int × Int) : Int := p.2
def proj3 (k : Int) (p : Int × Int) : Int := k * p.1 + p.2
def proj4 (k : Int) (p : Int × Int) : Int := -p.1 + k * p.2

def sqNormDG (p : Int × Int) : Nat :=
  max (Int.natAbs (4 * p.1 + p.2)) (Int.natAbs (-p.1 + 4 * p.2))

def l8ValDG (p : Int × Int) : Int :=
  (4 * p.1 + p.2) ^ 8 + (-p.1 + 4 * p.2) ^ 8

theorem dg_perm1 : Perm (A_dg.map proj1) (B_dg.map proj1) :=
  perm_of_sortInt_eq rfl

theorem dg_perm2 : Perm (A_dg.map proj2) (B_dg.map proj2) :=
  perm_of_sortInt_eq rfl

theorem dg_perm3 : Perm (A_dg.map (proj3 2)) (B_dg.map (proj3 2)) :=
  perm_of_sortInt_eq rfl

theorem dg_perm4 : Perm (A_dg.map (proj4 2)) (B_dg.map (proj4 2)) :=
  perm_of_sortInt_eq rfl

theorem dg_sqNorm_A : ∀ p ∈ A_dg, sqNormDG p = 17 := by
  intro p hp
  simp only [A_dg, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem dg_sqNorm_B : ∀ p ∈ B_dg, sqNormDG p = 19 := by
  intro p hp
  simp only [B_dg, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem dg_l8_A : ∀ p ∈ A_dg, l8ValDG p ≤ 15000000000 := by
  intro p hp
  simp only [A_dg, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dg_l8_B : ∀ p ∈ B_dg, 15000000000 < l8ValDG p := by
  intro p hp
  simp only [B_dg, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Theorem 1a: The rotated square K_0 = {max(|4x+y|, |-x+4y|) <= 18} (and its
    lattice intersection K_0 ∩ Z^2) is NOT representable as {sum_{j=1}^4 f_j(<x,v_j>) >= 0}
    for ANY four functions f_1..f_4 into ANY ordered additive commutative group G. -/
theorem daurat_gardner_square_nonadditive {G : Type} [OrderedAddCommGroup G]
    (f1 f2 f3 f4 : Int → G)
    (hRep : ∀ p : Int × Int,
      (sqNormDG p ≤ 18 ↔
        OrderedAddCommGroup.le OrderedAddCommGroup.zero
          (ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p)) ∧
      (18 < sqNormDG p →
        OrderedAddCommGroup.lt
          (ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p)
          OrderedAddCommGroup.zero)) :
    False := by
  apply switching_obstruction A_dg B_dg proj1 proj2 (proj3 2) (proj4 2)
    (by simp [B_dg]) dg_perm1 dg_perm2 dg_perm3 dg_perm4 f1 f2 f3 f4
  · intro a ha
    have h17 := dg_sqNorm_A a ha
    exact (hRep a).1.mp (by omega)
  · intro b hb
    have h19 := dg_sqNorm_B b hb
    exact (hRep b).2 (by omega)

/-- Theorem 1b: The smooth real-analytic strictly convex L_8 ball
    {(4x+y)^8 + (-x+4y)^8 <= 15*10^9} is NOT V_4-additive for ANY f_1..f_4. -/
theorem daurat_gardner_l8_nonadditive {G : Type} [OrderedAddCommGroup G]
    (f1 f2 f3 f4 : Int → G)
    (hRep : ∀ p : Int × Int,
      (l8ValDG p ≤ 15000000000 →
        OrderedAddCommGroup.le OrderedAddCommGroup.zero
          (ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p)) ∧
      (15000000000 < l8ValDG p →
        OrderedAddCommGroup.lt
          (ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p)
          OrderedAddCommGroup.zero)) :
    False := by
  apply switching_obstruction A_dg B_dg proj1 proj2 (proj3 2) (proj4 2)
    (by simp [B_dg]) dg_perm1 dg_perm2 dg_perm3 dg_perm4 f1 f2 f3 f4
  · intro a ha
    exact (hRep a).1 (dg_l8_A a ha)
  · intro b hb
    exact (hRep b).2 (dg_l8_B b hb)

/-! ## Section 5: Theorem 4 (Integer Family) -- Universal 4k + 4k Switching Family for ALL k >= 1 -/

private theorem int_sq_eq (x : Int) : x ^ 2 = x * x := by
  show x ^ (1 + 1) = x * x
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem int_mul_comm3 (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem int_add_sub_cancel_aux (k j : Int) :
    -(k * (2 * k - 1) - 4 * k * (k - 1 - j) - 2 * k) = k * (2 * k - 1) - 4 * k * j := by
  simp only [Int.mul_sub, Int.mul_one, Int.neg_sub, Int.mul_assoc]
  have h1 : k * (2 * k) = 2 * (k * k) := by rw [int_mul_comm3]
  rw [h1]; omega

private theorem int_y_rev_aux (k j : Int) :
    -(-k * (2 * k - 1) + 4 * k * (k - 1 - j) + 2 * k) = -k * (2 * k - 1) + 4 * k * j := by
  simp only [Int.mul_sub, Int.mul_one, Int.neg_sub, Int.neg_add, Int.neg_mul, Int.mul_assoc]
  have h1 : k * (2 * k) = 2 * (k * k) := by rw [int_mul_comm3]
  rw [h1]; omega

def negPt (p : Int × Int) : Int × Int := (-p.1, -p.2)

def ptAR (k j : Nat) : Int × Int :=
  let ki : Int := k
  let ji : Int := j
  (ki * (2 * ki + 1) - 2 * ji, -ki * (2 * ki - 1) + 4 * ki * ji)

def ptBR (k j : Nat) : Int × Int :=
  let ki : Int := k
  let ji : Int := j
  (ki * (2 * ki + 1) - 2 * ji, -ki * (2 * ki - 1) + 4 * ki * ji + 2 * ki)

def ptAT (k j : Nat) : Int × Int :=
  let ki : Int := k
  let ji : Int := j
  (ki * (2 * ki - 1) - 4 * ki * ji, ki * (2 * ki + 1) - 2 * ji)

def ptBT (k j : Nat) : Int × Int :=
  let ki : Int := k
  let ji : Int := j
  (ki * (2 * ki - 1) - 4 * ki * ji - 2 * ki, ki * (2 * ki + 1) - 2 * ji)

def listAR (k : Nat) : List (Int × Int) := (List.range k).map (ptAR k)
def listBR (k : Nat) : List (Int × Int) := (List.range k).map (ptBR k)
def listAT (k : Nat) : List (Int × Int) := (List.range k).map (ptAT k)
def listBT (k : Nat) : List (Int × Int) := (List.range k).map (ptBT k)

def A_fam (k : Nat) : List (Int × Int) :=
  listAR k ++ listAT k ++ (listAR k).map negPt ++ (listAT k).map negPt

def B_fam (k : Nat) : List (Int × Int) :=
  listBR k ++ listBT k ++ (listBR k).map negPt ++ (listBT k).map negPt

def sqNormFam (k : Nat) (p : Int × Int) : Int :=
  let ki : Int := k
  max (Int.ofNat (Int.natAbs (2 * ki * p.1 + p.2)))
      (Int.ofNat (Int.natAbs (-p.1 + 2 * ki * p.2)))

/- Helper lemmas on List.range for exact universal bijection proofs -/

theorem range_reverse_map {α : Type} (k : Nat) (f : Nat → α) :
    ((List.range k).map f).reverse = (List.range k).map (fun j => f (k - 1 - j)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
               List.length_range]

theorem range_shift_perm {α : Type} (k : Nat) (hk : 1 ≤ k) (f : Nat → α) :
    Perm ((List.range k).map f)
         ((List.range (k - 1)).map (fun j => f (j + 1)) ++ [f 0]) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ m =>
    have hsplit : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ i' => simp
    rw [hsplit, List.map_cons, List.map_map]
    change Perm ([f 0] ++ (List.range m).map (fun j => f (j + 1)))
      ((List.range m).map (fun j => f (j + 1)) ++ [f 0])
    exact Perm.append_comm [f 0] ((List.range m).map (fun j => f (j + 1)))

theorem range_tail_perm {α : Type} (k : Nat) (hk : 1 ≤ k) (f : Nat → α) :
    Perm ((List.range k).map f)
         ((List.range (k - 1)).map f ++ [f (k - 1)]) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ m =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact Perm.refl _

theorem range_map_eq {α : Type} (k : Nat) (f g : Nat → α)
    (h : ∀ j < k, f j = g j) : (List.range k).map f = (List.range k).map g := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi1

theorem perm_four_blocks {α : Type} {a1 a2 a3 a4 b1 b2 b3 b4 : List α}
    (h1 : Perm a1 b1) (h2 : Perm a2 b2) (h3 : Perm a3 b3) (h4 : Perm a4 b4) :
    Perm (a1 ++ a2 ++ a3 ++ a4) (b1 ++ b2 ++ b3 ++ b4) :=
  Perm.append (Perm.append (Perm.append h1 h2) h3) h4

theorem perm_swap_24 {α : Type} (x1 x2 x3 x4 : List α) :
    Perm (x1 ++ x2 ++ x3 ++ x4) (x1 ++ x4 ++ x3 ++ x2) := by
  have h1 : Perm (x2 ++ (x3 ++ x4)) ((x3 ++ x4) ++ x2) := Perm.append_comm x2 (x3 ++ x4)
  have h2 : Perm (x3 ++ x4) (x4 ++ x3) := Perm.append_comm x3 x4
  have h3 : Perm (x2 ++ x3 ++ x4) (x4 ++ x3 ++ x2) := by
    rw [List.append_assoc]
    exact Perm.trans h1 (Perm.append_right x2 h2)
  have h4 := Perm.append_left x1 h3
  simpa [List.append_assoc] using h4

theorem perm_swap_13 {α : Type} (x1 x2 x3 x4 : List α) :
    Perm (x1 ++ x2 ++ x3 ++ x4) (x3 ++ x2 ++ x1 ++ x4) := by
  have h1 : Perm (x1 ++ x2 ++ x3) (x3 ++ x2 ++ x1) := by
    have ha := Perm.append_comm (x1 ++ x2) x3
    have hb := Perm.append_left x3 (Perm.append_comm x1 x2)
    simpa [List.append_assoc] using Perm.trans ha hb
  exact Perm.append_right x4 h1

/- Exact projection bijections for ALL k >= 1 -/

theorem fam_perm1 (k : Nat) : Perm ((A_fam k).map proj1) ((B_fam k).map proj1) := by
  simp only [A_fam, B_fam, List.map_append, List.map_map]
  have hAR : (listAR k).map proj1 = (listBR k).map proj1 := by
    simp only [listAR, listBR, List.map_map]
    apply range_map_eq; intro j _; rfl
  have hARn : (listAR k).map (proj1 ∘ negPt) = (listBR k).map (proj1 ∘ negPt) := by
    simp only [listAR, listBR, List.map_map]
    apply range_map_eq; intro j _; rfl
  have hAT : Perm ((listAT k).map proj1) ((listBT k).map (proj1 ∘ negPt)) := by
    have hrev := Perm.reverse_perm ((listBT k).map (proj1 ∘ negPt))
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    simp only [listAT, listBT, List.map_map]
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    simp only [Function.comp, proj1, negPt, ptAT, ptBT]
    have hsub : ((k - 1 - j : Nat) : Int) = (k : Int) - 1 - (j : Int) := by omega
    rw [hsub]; exact int_add_sub_cancel_aux (k : Int) (j : Int)
  have hATn : Perm ((listAT k).map (proj1 ∘ negPt)) ((listBT k).map proj1) := by
    have hrev := Perm.reverse_perm ((listBT k).map proj1)
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    simp only [listAT, listBT, List.map_map]
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    simp only [Function.comp, proj1, negPt, ptAT, ptBT]
    have hsub : ((k - 1 - j : Nat) : Int) = (k : Int) - 1 - (j : Int) := by omega
    rw [hsub]
    have haux := int_add_sub_cancel_aux (k : Int) (j : Int)
    omega
  exact Perm.trans (perm_four_blocks (Perm.of_eq hAR) hAT (Perm.of_eq hARn) hATn)
    (perm_swap_24 _ _ _ _)

theorem fam_perm2 (k : Nat) : Perm ((A_fam k).map proj2) ((B_fam k).map proj2) := by
  simp only [A_fam, B_fam, List.map_append, List.map_map]
  have hAT : (listAT k).map proj2 = (listBT k).map proj2 := by
    simp only [listAT, listBT, List.map_map]
    apply range_map_eq; intro j _; rfl
  have hATn : (listAT k).map (proj2 ∘ negPt) = (listBT k).map (proj2 ∘ negPt) := by
    simp only [listAT, listBT, List.map_map]
    apply range_map_eq; intro j _; rfl
  have hAR : Perm ((listAR k).map proj2) ((listBR k).map (proj2 ∘ negPt)) := by
    have hrev := Perm.reverse_perm ((listBR k).map (proj2 ∘ negPt))
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    simp only [listAR, listBR, List.map_map]
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    simp only [Function.comp, proj2, negPt, ptAR, ptBR]
    have hsub : ((k - 1 - j : Nat) : Int) = (k : Int) - 1 - (j : Int) := by omega
    rw [hsub]; exact int_y_rev_aux (k : Int) (j : Int)
  have hARn : Perm ((listAR k).map (proj2 ∘ negPt)) ((listBR k).map proj2) := by
    have hrev := Perm.reverse_perm ((listBR k).map proj2)
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    simp only [listAR, listBR, List.map_map]
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    simp only [Function.comp, proj2, negPt, ptAR, ptBR]
    have hsub : ((k - 1 - j : Nat) : Int) = (k : Int) - 1 - (j : Int) := by omega
    rw [hsub]
    have haux := int_y_rev_aux (k : Int) (j : Int)
    omega
  exact Perm.trans (perm_four_blocks hAR (Perm.of_eq hAT) hARn (Perm.of_eq hATn))
    (perm_swap_13 _ _ _ _)

private theorem p3_step_R (k j : Nat) :
    proj3 k (ptAR k (j + 1)) = proj3 k (ptBR k j) := by
  simp only [proj3, ptAR, ptBR]
  have h : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
  rw [h]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_assoc]
  have h1 : (k : Int) * (2 * (j : Int)) = 2 * ((k : Int) * (j : Int)) := by rw [int_mul_comm3]
  have h2 : (k : Int) * 2 = 2 * (k : Int) := Int.mul_comm _ _
  rw [h1, h2]; omega

private theorem p3_corner_RT (k : Nat) (hk : 1 ≤ k) :
    proj3 k (ptAT k 0) = proj3 k (ptBR k (k - 1)) := by
  simp only [proj3, ptAT, ptBR]
  have hsub : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hsub]
  simp only [Int.ofNat_zero, Int.mul_zero, Int.sub_zero, Int.mul_add, Int.mul_sub,
             Int.mul_one, Int.neg_mul, Int.mul_assoc]
  have h1 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  have h2 : (k : Int) * (2 * ((k : Int) * (k : Int))) = 2 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  have h3 : (k : Int) * 2 = 2 * (k : Int) := Int.mul_comm _ _
  rw [h1, h2, h3]; omega

private theorem p3_corner_R0 (k : Nat) :
    proj3 k (ptAR k 0) = proj3 k (ptBT k 0) := by
  simp only [proj3, ptAR, ptBT]
  simp only [Int.ofNat_zero, Int.mul_zero, Int.sub_zero, Int.add_zero, Int.mul_add, Int.mul_sub,
             Int.mul_one, Int.neg_mul]
  have h1 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  have h2 : (k : Int) * (2 * ((k : Int) * (k : Int))) = 2 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  rw [h1, h2]; omega

private theorem p3_step_T (k j : Nat) (hj : j < k - 1) :
    proj3 k (ptAT k (j + 1)) = proj3 k (negPt (ptBT k (k - 1 - j))) := by
  simp only [proj3, ptAT, ptBT, negPt]
  have h1 : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
  have hsub : ((k - 1 - j : Nat) : Int) = (k : Int) - 1 - (j : Int) := by omega
  rw [h1, hsub]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.neg_sub, Int.mul_assoc]
  have c1 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  have c2 : (k : Int) * (2 * ((k : Int) * (k : Int))) = 2 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  have c3 : (k : Int) * (4 * ((k : Int) * (j : Int))) = 4 * ((k : Int) * ((k : Int) * (j : Int))) := by
    rw [int_mul_comm3]
  have c4 : (k : Int) * (4 * ((k : Int) * (k : Int))) = 4 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  have c5 : (k : Int) * (4 * (k : Int)) = 4 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  rw [c1, c2, c3, c4, c5]; omega

private theorem proj3_neg (k : Int) (p : Int × Int) : proj3 k (negPt p) = -proj3 k p := by
  simp only [proj3, negPt, Int.mul_neg, Int.neg_add]

private theorem proj4_neg (k : Int) (p : Int × Int) : proj4 k (negPt p) = -proj4 k p := by
  simp only [proj4, negPt, Int.mul_neg, Int.neg_add, Int.neg_neg]

private theorem p4_step_T (k j : Nat) :
    proj4 k (ptAT k (j + 1)) = proj4 k (ptBT k j) := by
  simp only [proj4, ptAT, ptBT]
  have h : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
  rw [h]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.neg_sub, Int.mul_assoc]
  have h1 : (k : Int) * (2 * (j : Int)) = 2 * ((k : Int) * (j : Int)) := by rw [int_mul_comm3]
  have h2 : (k : Int) * 2 = 2 * (k : Int) := Int.mul_comm _ _
  rw [h1, h2]; omega

private theorem p4_corner_TR (k : Nat) (hk : 1 ≤ k) :
    proj4 k (negPt (ptAR k 0)) = proj4 k (ptBT k (k - 1)) := by
  simp only [proj4, ptAR, ptBT, negPt]
  have hsub : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hsub]
  simp only [Int.ofNat_zero, Int.mul_zero, Int.sub_zero, Int.add_zero, Int.mul_add, Int.mul_sub,
             Int.mul_one, Int.neg_sub, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
  have c1 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  have c2 : (k : Int) * (2 * ((k : Int) * (k : Int))) = 2 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  have c3 : (k : Int) * 2 = 2 * (k : Int) := Int.mul_comm _ _
  rw [c1, c2, c3]; omega

private theorem p4_corner_T0 (k : Nat) :
    proj4 k (ptAT k 0) = proj4 k (negPt (ptBR k 0)) := by
  simp only [proj4, ptAT, ptBR, negPt]
  simp only [Int.ofNat_zero, Int.mul_zero, Int.sub_zero, Int.add_zero, Int.mul_add, Int.mul_sub,
             Int.mul_one, Int.neg_sub, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have c1 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  have c2 : (k : Int) * (2 * ((k : Int) * (k : Int))) = 2 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  rw [c1, c2]; omega

private theorem p4_step_R (k j : Nat) (hj : j < k - 1) :
    proj4 k (ptAR k (j + 1)) = proj4 k (negPt (ptBR k (k - 1 - j))) := by
  simp only [proj4, ptAR, ptBR, negPt]
  have h1 : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
  have hsub : ((k - 1 - j : Nat) : Int) = (k : Int) - 1 - (j : Int) := by omega
  rw [h1, hsub]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.neg_sub, Int.neg_add,
             Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have c1 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  have c2 : (k : Int) * (2 * ((k : Int) * (k : Int))) = 2 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  have c3 : (k : Int) * (4 * ((k : Int) * (j : Int))) = 4 * ((k : Int) * ((k : Int) * (j : Int))) := by
    rw [int_mul_comm3]
  have c4 : (k : Int) * (4 * ((k : Int) * (k : Int))) = 4 * ((k : Int) * ((k : Int) * (k : Int))) := by
    rw [int_mul_comm3]
  have c5 : (k : Int) * (4 * (k : Int)) = 4 * ((k : Int) * (k : Int)) := by rw [int_mul_comm3]
  rw [c1, c2, c3, c4, c5]; omega

theorem fam_perm3 (k : Nat) (hk : 1 ≤ k) :
    Perm ((A_fam k).map (proj3 k)) ((B_fam k).map (proj3 k)) := by
  simp only [A_fam, B_fam, listAR, listBR, listAT, listBT, List.map_append, List.map_map]
  have hA1 := range_shift_perm k hk (fun j => proj3 k (ptAR k j))
  have hA2 := range_shift_perm k hk (fun j => proj3 k (ptAT k j))
  have hA3 := range_shift_perm k hk (fun j => proj3 k (negPt (ptAR k j)))
  have hA4 := range_shift_perm k hk (fun j => proj3 k (negPt (ptAT k j)))
  have hB1 := range_tail_perm k hk (fun j => proj3 k (ptBR k j))
  have hB2 := range_shift_perm k hk (fun j => proj3 k (ptBT k j))
  have hB3 := range_tail_perm k hk (fun j => proj3 k (negPt (ptBR k j)))
  have hB4 := range_shift_perm k hk (fun j => proj3 k (negPt (ptBT k j)))
  have m1 : (List.range (k - 1)).map (fun j => proj3 k (ptAR k (j + 1))) =
      (List.range (k - 1)).map (fun j => proj3 k (ptBR k j)) :=
    range_map_eq (k - 1) _ _ (fun j _ => p3_step_R k j)
  have e1 : [proj3 k (ptAR k 0)] = [proj3 k (ptBT k 0)] := by rw [p3_corner_R0]
  have e2 : [proj3 k (ptAT k 0)] = [proj3 k (ptBR k (k - 1))] := by rw [p3_corner_RT k hk]
  have m2 : Perm ((List.range (k - 1)).map (fun j => proj3 k (ptAT k (j + 1))))
      ((List.range (k - 1)).map (fun j => proj3 k (negPt (ptBT k (j + 1))))) := by
    have hrev := Perm.reverse_perm ((List.range (k - 1)).map (fun j => proj3 k (negPt (ptBT k (j + 1)))))
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    have hidx : k - 1 - 1 - j + 1 = k - 1 - j := by omega
    rw [hidx]
    exact (p3_step_T k j hj).symm
  have m3 : (List.range (k - 1)).map (fun j => proj3 k (negPt (ptAR k (j + 1)))) =
      (List.range (k - 1)).map (fun j => proj3 k (negPt (ptBR k j))) :=
    range_map_eq (k - 1) _ _ (fun j _ => by rw [proj3_neg, proj3_neg, p3_step_R])
  have e3 : [proj3 k (negPt (ptAR k 0))] = [proj3 k (negPt (ptBT k 0))] := by
    rw [proj3_neg, proj3_neg, p3_corner_R0]
  have e4 : [proj3 k (negPt (ptAT k 0))] = [proj3 k (negPt (ptBR k (k - 1)))] := by
    rw [proj3_neg, proj3_neg, p3_corner_RT k hk]
  have m4 : Perm ((List.range (k - 1)).map (fun j => proj3 k (negPt (ptAT k (j + 1)))))
      ((List.range (k - 1)).map (fun j => proj3 k (ptBT k (j + 1)))) := by
    have hrev := Perm.reverse_perm ((List.range (k - 1)).map (fun j => proj3 k (ptBT k (j + 1))))
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    have hidx : k - 1 - 1 - j + 1 = k - 1 - j := by omega
    rw [hidx]
    have hst := p3_step_T k j hj
    rw [proj3_neg] at hst ⊢
    rw [hst, Int.neg_neg]
  have hLHS : Perm (((List.range k).map (proj3 k ∘ ptAR k) ++
      (List.range k).map (proj3 k ∘ ptAT k) ++
      (List.range k).map ((proj3 k ∘ negPt) ∘ ptAR k) ++
      (List.range k).map ((proj3 k ∘ negPt) ∘ ptAT k)))
      (((List.range (k - 1)).map (fun j => proj3 k (ptBR k j)) ++ [proj3 k (ptBT k 0)]) ++
       ((List.range (k - 1)).map (fun j => proj3 k (negPt (ptBT k (j + 1)))) ++ [proj3 k (ptBR k (k - 1))]) ++
       ((List.range (k - 1)).map (fun j => proj3 k (negPt (ptBR k j))) ++ [proj3 k (negPt (ptBT k 0))]) ++
       ((List.range (k - 1)).map (fun j => proj3 k (ptBT k (j + 1))) ++ [proj3 k (negPt (ptBR k (k - 1)))])) := by
    apply perm_four_blocks
    · exact Perm.trans hA1 (Perm.append (Perm.of_eq m1) (Perm.of_eq e1))
    · exact Perm.trans hA2 (Perm.append m2 (Perm.of_eq e2))
    · exact Perm.trans hA3 (Perm.append (Perm.of_eq m3) (Perm.of_eq e3))
    · exact Perm.trans hA4 (Perm.append m4 (Perm.of_eq e4))
  have hRHS : Perm (((List.range k).map (proj3 k ∘ ptBR k) ++
      (List.range k).map (proj3 k ∘ ptBT k) ++
      (List.range k).map ((proj3 k ∘ negPt) ∘ ptBR k) ++
      (List.range k).map ((proj3 k ∘ negPt) ∘ ptBT k)))
      (((List.range (k - 1)).map (fun j => proj3 k (ptBR k j)) ++ [proj3 k (ptBR k (k - 1))]) ++
       ((List.range (k - 1)).map (fun j => proj3 k (ptBT k (j + 1))) ++ [proj3 k (ptBT k 0)]) ++
       ((List.range (k - 1)).map (fun j => proj3 k (negPt (ptBR k j))) ++ [proj3 k (negPt (ptBR k (k - 1)))]) ++
       ((List.range (k - 1)).map (fun j => proj3 k (negPt (ptBT k (j + 1)))) ++ [proj3 k (negPt (ptBT k 0))])) := by
    exact perm_four_blocks hB1 hB2 hB3 hB4
  let X1 := (List.range (k - 1)).map (fun j => proj3 k (ptBR k j))
  let X2 := [proj3 k (ptBT k 0)]
  let X3 := (List.range (k - 1)).map (fun j => proj3 k (negPt (ptBT k (j + 1))))
  let X4 := [proj3 k (ptBR k (k - 1))]
  let X5 := (List.range (k - 1)).map (fun j => proj3 k (negPt (ptBR k j)))
  let X6 := [proj3 k (negPt (ptBT k 0))]
  let X7 := (List.range (k - 1)).map (fun j => proj3 k (ptBT k (j + 1)))
  let X8 := [proj3 k (negPt (ptBR k (k - 1)))]
  have hmid : Perm ((X1 ++ X2) ++ (X3 ++ X4) ++ (X5 ++ X6) ++ (X7 ++ X8))
                   ((X1 ++ X4) ++ (X7 ++ X2) ++ (X5 ++ X8) ++ (X3 ++ X6)) := by
    have p12 : Perm ((X1 ++ X2) ++ (X3 ++ X4)) ((X1 ++ X4) ++ (X3 ++ X2)) := by
      have s := perm_swap_24 X1 X2 X3 X4
      simpa [List.append_assoc] using s
    have p56 : Perm ((X5 ++ X6) ++ (X7 ++ X8)) ((X5 ++ X8) ++ (X7 ++ X6)) := by
      have s := perm_swap_24 X5 X6 X7 X8
      simpa [List.append_assoc] using s
    have step1 : Perm (((X1 ++ X2) ++ (X3 ++ X4)) ++ ((X5 ++ X6) ++ (X7 ++ X8)))
                      (((X1 ++ X4) ++ (X3 ++ X2)) ++ ((X5 ++ X8) ++ (X7 ++ X6))) :=
      Perm.append p12 p56
    have step2 : Perm ((X3 ++ X2) ++ ((X5 ++ X8) ++ (X7 ++ X6)))
                      ((X7 ++ X2) ++ ((X5 ++ X8) ++ (X3 ++ X6))) := by
      have q1 : Perm (X3 ++ (X2 ++ (X5 ++ X8)) ++ X7) (X7 ++ (X2 ++ (X5 ++ X8)) ++ X3) :=
        perm_swap_13 X3 (X2 ++ (X5 ++ X8)) X7 [] |> fun h => by simpa using h
      have q2 := Perm.append_right X6 q1
      simpa [List.append_assoc] using q2
    have step3 := Perm.append_left (X1 ++ X4) step2
    have hcomb := Perm.trans step1 (by simpa [List.append_assoc] using step3)
    simpa [List.append_assoc] using hcomb
  exact Perm.trans hLHS (Perm.trans hmid (Perm.symm hRHS))

theorem fam_perm4 (k : Nat) (hk : 1 ≤ k) :
    Perm ((A_fam k).map (proj4 k)) ((B_fam k).map (proj4 k)) := by
  simp only [A_fam, B_fam, listAR, listBR, listAT, listBT, List.map_append, List.map_map]
  have hA1 := range_shift_perm k hk (fun j => proj4 k (ptAR k j))
  have hA2 := range_shift_perm k hk (fun j => proj4 k (ptAT k j))
  have hA3 := range_shift_perm k hk (fun j => proj4 k (negPt (ptAR k j)))
  have hA4 := range_shift_perm k hk (fun j => proj4 k (negPt (ptAT k j)))
  have hB1 := range_shift_perm k hk (fun j => proj4 k (ptBR k j))
  have hB2 := range_tail_perm k hk (fun j => proj4 k (ptBT k j))
  have hB3 := range_shift_perm k hk (fun j => proj4 k (negPt (ptBR k j)))
  have hB4 := range_tail_perm k hk (fun j => proj4 k (negPt (ptBT k j)))
  have m1 : Perm ((List.range (k - 1)).map (fun j => proj4 k (ptAR k (j + 1))))
      ((List.range (k - 1)).map (fun j => proj4 k (negPt (ptBR k (j + 1))))) := by
    have hrev := Perm.reverse_perm ((List.range (k - 1)).map (fun j => proj4 k (negPt (ptBR k (j + 1)))))
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    have hidx : k - 1 - 1 - j + 1 = k - 1 - j := by omega
    rw [hidx]
    exact (p4_step_R k j hj).symm
  have e1 : [proj4 k (ptAR k 0)] = [proj4 k (negPt (ptBT k (k - 1)))] := by
    have h := p4_corner_TR k hk
    rw [proj4_neg] at h ⊢
    congr 1
    have h2 := congrArg (fun z : Int => -z) h
    simpa [Int.neg_neg] using h2
  have m2 : (List.range (k - 1)).map (fun j => proj4 k (ptAT k (j + 1))) =
      (List.range (k - 1)).map (fun j => proj4 k (ptBT k j)) :=
    range_map_eq (k - 1) _ _ (fun j _ => p4_step_T k j)
  have e2 : [proj4 k (ptAT k 0)] = [proj4 k (negPt (ptBR k 0))] := by rw [p4_corner_T0]
  have m3 : Perm ((List.range (k - 1)).map (fun j => proj4 k (negPt (ptAR k (j + 1)))))
      ((List.range (k - 1)).map (fun j => proj4 k (ptBR k (j + 1)))) := by
    have hrev := Perm.reverse_perm ((List.range (k - 1)).map (fun j => proj4 k (ptBR k (j + 1))))
    apply Perm.symm
    apply Perm.trans (Perm.symm hrev)
    apply Perm.of_eq
    rw [range_reverse_map]
    apply range_map_eq
    intro j hj
    have hidx : k - 1 - 1 - j + 1 = k - 1 - j := by omega
    rw [hidx]
    have hst := p4_step_R k j hj
    rw [proj4_neg] at hst ⊢
    rw [hst, Int.neg_neg]
  have e3 : [proj4 k (negPt (ptAR k 0))] = [proj4 k (ptBT k (k - 1))] := by
    rw [p4_corner_TR k hk]
  have m4 : (List.range (k - 1)).map (fun j => proj4 k (negPt (ptAT k (j + 1)))) =
      (List.range (k - 1)).map (fun j => proj4 k (negPt (ptBT k j))) :=
    range_map_eq (k - 1) _ _ (fun j _ => by rw [proj4_neg, proj4_neg, p4_step_T])
  have e4 : [proj4 k (negPt (ptAT k 0))] = [proj4 k (ptBR k 0)] := by
    have h := p4_corner_T0 k
    rw [proj4_neg] at h ⊢
    congr 1
    have h2 := congrArg (fun z : Int => -z) h
    simpa [Int.neg_neg] using h2
  have hLHS : Perm (((List.range k).map (proj4 k ∘ ptAR k) ++
      (List.range k).map (proj4 k ∘ ptAT k) ++
      (List.range k).map ((proj4 k ∘ negPt) ∘ ptAR k) ++
      (List.range k).map ((proj4 k ∘ negPt) ∘ ptAT k)))
      (((List.range (k - 1)).map (fun j => proj4 k (negPt (ptBR k (j + 1)))) ++ [proj4 k (negPt (ptBT k (k - 1)))]) ++
       ((List.range (k - 1)).map (fun j => proj4 k (ptBT k j)) ++ [proj4 k (negPt (ptBR k 0))]) ++
       ((List.range (k - 1)).map (fun j => proj4 k (ptBR k (j + 1))) ++ [proj4 k (ptBT k (k - 1))]) ++
       ((List.range (k - 1)).map (fun j => proj4 k (negPt (ptBT k j))) ++ [proj4 k (ptBR k 0)])) := by
    apply perm_four_blocks
    · exact Perm.trans hA1 (Perm.append m1 (Perm.of_eq e1))
    · exact Perm.trans hA2 (Perm.append (Perm.of_eq m2) (Perm.of_eq e2))
    · exact Perm.trans hA3 (Perm.append m3 (Perm.of_eq e3))
    · exact Perm.trans hA4 (Perm.append (Perm.of_eq m4) (Perm.of_eq e4))
  have hRHS : Perm (((List.range k).map (proj4 k ∘ ptBR k) ++
      (List.range k).map (proj4 k ∘ ptBT k) ++
      (List.range k).map ((proj4 k ∘ negPt) ∘ ptBR k) ++
      (List.range k).map ((proj4 k ∘ negPt) ∘ ptBT k)))
      (((List.range (k - 1)).map (fun j => proj4 k (ptBR k (j + 1))) ++ [proj4 k (ptBR k 0)]) ++
       ((List.range (k - 1)).map (fun j => proj4 k (ptBT k j)) ++ [proj4 k (ptBT k (k - 1))]) ++
       ((List.range (k - 1)).map (fun j => proj4 k (negPt (ptBR k (j + 1)))) ++ [proj4 k (negPt (ptBR k 0))]) ++
       ((List.range (k - 1)).map (fun j => proj4 k (negPt (ptBT k j))) ++ [proj4 k (negPt (ptBT k (k - 1)))])) := by
    exact perm_four_blocks hB1 hB2 hB3 hB4
  let Y1 := (List.range (k - 1)).map (fun j => proj4 k (negPt (ptBR k (j + 1))))
  let Y2 := [proj4 k (negPt (ptBT k (k - 1)))]
  let Y3 := (List.range (k - 1)).map (fun j => proj4 k (ptBT k j))
  let Y4 := [proj4 k (negPt (ptBR k 0))]
  let Y5 := (List.range (k - 1)).map (fun j => proj4 k (ptBR k (j + 1)))
  let Y6 := [proj4 k (ptBT k (k - 1))]
  let Y7 := (List.range (k - 1)).map (fun j => proj4 k (negPt (ptBT k j)))
  let Y8 := [proj4 k (ptBR k 0)]
  have hmid : Perm ((Y1 ++ Y2) ++ (Y3 ++ Y4) ++ (Y5 ++ Y6) ++ (Y7 ++ Y8))
                   ((Y5 ++ Y8) ++ (Y3 ++ Y6) ++ (Y1 ++ Y4) ++ (Y7 ++ Y2)) := by
    have s1 := perm_swap_13 (Y1 ++ Y2) (Y3 ++ Y4) (Y5 ++ Y6) (Y7 ++ Y8)
    have p1 := perm_swap_24 Y5 Y6 Y3 Y4
    have p2 := perm_swap_24 Y1 Y2 Y7 Y8
    have s2 : Perm (((Y5 ++ Y6) ++ (Y3 ++ Y4)) ++ ((Y1 ++ Y2) ++ (Y7 ++ Y8)))
                   (((Y5 ++ Y4) ++ (Y3 ++ Y6)) ++ ((Y1 ++ Y8) ++ (Y7 ++ Y2))) :=
      Perm.append (by simpa [List.append_assoc] using p1) (by simpa [List.append_assoc] using p2)
    have s3 : Perm ((Y4 ++ (Y3 ++ Y6) ++ Y1) ++ Y8) ((Y8 ++ (Y3 ++ Y6) ++ Y1) ++ Y4) := by
      have q := perm_swap_13 Y4 ((Y3 ++ Y6) ++ Y1) Y8 []
      simpa [List.append_assoc] using q
    have s4 := Perm.append_left Y5 (Perm.append_right (Y7 ++ Y2) s3)
    have h12 := Perm.trans (by simpa [List.append_assoc] using s1) s2
    have h123 := Perm.trans h12 (by simpa [List.append_assoc] using s4)
    simpa [List.append_assoc] using h123
  exact Perm.trans hLHS (Perm.trans hmid (Perm.symm hRHS))

/- Exact rotated-square norm bounds for ALL k >= 1 -/

private theorem natAbs_of_nonneg (z : Int) (hz : 0 ≤ z) : Int.ofNat (Int.natAbs z) = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => omega

private theorem natAbs_le_of_bounds (z M : Int) (h1 : -M ≤ z) (h2 : z ≤ M) :
    Int.ofNat (Int.natAbs z) ≤ M := by
  cases z with
  | ofNat n => exact h2
  | negSucc n =>
    change ((n + 1 : Nat) : Int) ≤ M
    omega

private theorem int_max_eq_left {a b : Int} (h : b ≤ a) : max a b = a := by
  omega

private theorem int_max_eq_right {a b : Int} (h : a ≤ b) : max a b = b := by
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

private theorem int_4k2_add_1_nonneg (k : Int) : 0 ≤ 4 * k ^ 2 + 1 := by
  rw [int_sq_eq]; have h0 := int_sq_nonneg k; omega

private theorem int_4k2_add_3_nonneg (k : Int) : 0 ≤ 4 * k ^ 2 + 3 := by
  rw [int_sq_eq]; have h0 := int_sq_nonneg k; omega

private theorem int_k_sq_le_k_cube (ki : Int) (hki : 1 ≤ ki) : 0 ≤ ki * (4 * ki ^ 2 + 1) :=
  Int.mul_nonneg (by omega) (int_4k2_add_1_nonneg ki)

theorem sqNormFam_neg (k : Nat) (p : Int × Int) : sqNormFam k (negPt p) = sqNormFam k p := by
  simp only [sqNormFam, negPt]
  have h1 : 2 * (k : Int) * (-p.1) + -p.2 = -(2 * (k : Int) * p.1 + p.2) := by
    rw [Int.mul_neg, Int.neg_add]
  have h2 : -(-p.1) + 2 * (k : Int) * (-p.2) = -(-p.1 + 2 * (k : Int) * p.2) := by
    rw [Int.mul_neg, Int.neg_add]
  rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg]

private theorem norm_alg_uR (k j : Int) :
    2 * k * (k * (2 * k + 1) - 2 * j) + (-k * (2 * k - 1) + 4 * k * j) = k * (4 * k ^ 2 + 1) := by
  rw [int_sq_eq]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.neg_mul, Int.mul_assoc]
  have c1 : k * (2 * k) = 2 * (k * k) := by rw [int_mul_comm3]
  have c2 : k * (2 * (k * k)) = 2 * (k * (k * k)) := by rw [int_mul_comm3]
  have c3 : k * (4 * (k * k)) = 4 * (k * (k * k)) := by rw [int_mul_comm3]
  have c4 : k * (2 * j) = 2 * (k * j) := by rw [int_mul_comm3]
  rw [c1, c2, c3, c4]; omega

private theorem norm_alg_vR (k j : Int) :
    -(k * (2 * k + 1) - 2 * j) + 2 * k * (-k * (2 * k - 1) + 4 * k * j) = (-k + 2 * j) * (4 * k ^ 2 + 1) := by
  rw [int_sq_eq]
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.mul_one,
             Int.neg_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have c1 : k * (2 * k) = 2 * (k * k) := by rw [int_mul_comm3]
  have c2 : k * (2 * (k * k)) = 2 * (k * (k * k)) := by rw [int_mul_comm3]
  have c3 : k * (4 * (k * k)) = 4 * (k * (k * k)) := by rw [int_mul_comm3]
  have c4 : k * (4 * (k * j)) = 4 * (k * (k * j)) := by rw [int_mul_comm3]
  have c5 : j * (4 * (k * k)) = 4 * (k * (k * j)) := by
    rw [int_mul_comm3, Int.mul_comm j (k * k), Int.mul_assoc]
  rw [c1, c2, c3, c4, c5]; omega

private theorem norm_alg_uT (k j : Int) :
    2 * k * (k * (2 * k - 1) - 4 * k * j) + (k * (2 * k + 1) - 2 * j) = (k - 2 * j) * (4 * k ^ 2 + 1) := by
  rw [int_sq_eq]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_assoc]
  have c1 : k * (2 * k) = 2 * (k * k) := by rw [int_mul_comm3]
  have c2 : k * (2 * (k * k)) = 2 * (k * (k * k)) := by rw [int_mul_comm3]
  have c3 : k * (4 * (k * k)) = 4 * (k * (k * k)) := by rw [int_mul_comm3]
  have c4 : k * (4 * (k * j)) = 4 * (k * (k * j)) := by rw [int_mul_comm3]
  have c5 : j * (4 * (k * k)) = 4 * (k * (k * j)) := by
    rw [int_mul_comm3, Int.mul_comm j (k * k), Int.mul_assoc]
  rw [c1, c2, c3, c4, c5]; omega

private theorem norm_alg_vT (k j : Int) :
    -(k * (2 * k - 1) - 4 * k * j) + 2 * k * (k * (2 * k + 1) - 2 * j) = k * (4 * k ^ 2 + 1) := by
  rw [int_sq_eq]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.neg_sub, Int.mul_assoc]
  have c1 : k * (2 * k) = 2 * (k * k) := by rw [int_mul_comm3]
  have c2 : k * (2 * (k * k)) = 2 * (k * (k * k)) := by rw [int_mul_comm3]
  have c3 : k * (4 * (k * k)) = 4 * (k * (k * k)) := by rw [int_mul_comm3]
  have c4 : k * (2 * j) = 2 * (k * j) := by rw [int_mul_comm3]
  rw [c1, c2, c3, c4]; omega

theorem sqNormFam_AR (k j : Nat) (hk : 1 ≤ k) (hj : j < k) :
    sqNormFam k (ptAR k j) = (k : Int) * (4 * (k : Int) ^ 2 + 1) := by
  simp only [sqNormFam, ptAR]
  have hki : (1 : Int) ≤ k := by omega
  have hji0 : (0 : Int) ≤ j := by omega
  have hjik : (j : Int) ≤ (k : Int) - 1 := by omega
  rw [norm_alg_uR, norm_alg_vR]
  have hpos := int_4k2_add_1_nonneg (k : Int)
  have hM := int_k_sq_le_k_cube (k : Int) hki
  rw [natAbs_of_nonneg _ hM]
  have hlo : -((k : Int) * (4 * (k : Int) ^ 2 + 1)) ≤ (-(k : Int) + 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) := by
    have hmul := Int.mul_le_mul_of_nonneg_right (a := -(k : Int)) (b := -(k : Int) + 2 * (j : Int)) (by omega) hpos
    rw [Int.neg_mul] at hmul; exact hmul
  have hhi : (-(k : Int) + 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) ≤ (k : Int) * (4 * (k : Int) ^ 2 + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hpos
  exact int_max_eq_left (natAbs_le_of_bounds _ _ hlo hhi)

theorem sqNormFam_AT (k j : Nat) (hk : 1 ≤ k) (hj : j < k) :
    sqNormFam k (ptAT k j) = (k : Int) * (4 * (k : Int) ^ 2 + 1) := by
  simp only [sqNormFam, ptAT]
  have hki : (1 : Int) ≤ k := by omega
  have hji0 : (0 : Int) ≤ j := by omega
  have hjik : (j : Int) ≤ (k : Int) - 1 := by omega
  rw [norm_alg_uT, norm_alg_vT]
  have hpos := int_4k2_add_1_nonneg (k : Int)
  have hM := int_k_sq_le_k_cube (k : Int) hki
  rw [natAbs_of_nonneg _ hM]
  have hlo : -((k : Int) * (4 * (k : Int) ^ 2 + 1)) ≤ ((k : Int) - 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) := by
    have hmul := Int.mul_le_mul_of_nonneg_right (a := -(k : Int)) (b := (k : Int) - 2 * (j : Int)) (by omega) hpos
    rw [Int.neg_mul] at hmul; exact hmul
  have hhi : ((k : Int) - 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) ≤ (k : Int) * (4 * (k : Int) ^ 2 + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hpos
  exact int_max_eq_right (natAbs_le_of_bounds _ _ hlo hhi)

theorem sqNormFam_BR (k j : Nat) (hk : 1 ≤ k) (hj : j < k) :
    sqNormFam k (ptBR k j) = (k : Int) * (4 * (k : Int) ^ 2 + 3) := by
  simp only [sqNormFam, ptBR]
  have hki : (1 : Int) ≤ k := by omega
  have hji0 : (0 : Int) ≤ j := by omega
  have hjik : (j : Int) ≤ (k : Int) - 1 := by omega
  have hu : 2 * (k : Int) * ((k : Int) * (2 * (k : Int) + 1) - 2 * (j : Int)) +
      (-(k : Int) * (2 * (k : Int) - 1) + 4 * (k : Int) * (j : Int) + 2 * (k : Int)) =
      (k : Int) * (4 * (k : Int) ^ 2 + 3) := by
    have h0 := norm_alg_uR (k : Int) (j : Int)
    have h1 : (k : Int) * (4 * (k : Int) ^ 2 + 3) = (k : Int) * (4 * (k : Int) ^ 2 + 1) + 2 * (k : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_comm (k : Int) 3, Int.mul_comm (k : Int) 1]; omega
    omega
  have hv : -((k : Int) * (2 * (k : Int) + 1) - 2 * (j : Int)) +
      2 * (k : Int) * (-(k : Int) * (2 * (k : Int) - 1) + 4 * (k : Int) * (j : Int) + 2 * (k : Int)) =
      (-(k : Int) + 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) + 4 * (k : Int) ^ 2 := by
    have h0 := norm_alg_vR (k : Int) (j : Int)
    rw [int_sq_eq] at h0 ⊢
    rw [Int.mul_add (2 * (k : Int))]
    have h4 : 2 * (k : Int) * (2 * (k : Int)) = 4 * ((k : Int) * (k : Int)) := by
      rw [Int.mul_assoc, int_mul_comm3 (k : Int) 2 (k : Int), ← Int.mul_assoc]; rfl
    omega
  rw [hu, hv]
  have hpos := int_4k2_add_1_nonneg (k : Int)
  have hM : 0 ≤ (k : Int) * (4 * (k : Int) ^ 2 + 3) := Int.mul_nonneg (by omega) (int_4k2_add_3_nonneg (k : Int))
  rw [natAbs_of_nonneg _ hM]
  have h4k2 : 0 ≤ 4 * (k : Int) ^ 2 := by rw [int_sq_eq]; have h0 := int_sq_nonneg (k : Int); omega
  have hlo : -((k : Int) * (4 * (k : Int) ^ 2 + 3)) ≤
      (-(k : Int) + 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) + 4 * (k : Int) ^ 2 := by
    have h1 := Int.mul_le_mul_of_nonneg_right (a := -(k : Int)) (b := -(k : Int) + 2 * (j : Int)) (by omega) hpos
    rw [Int.neg_mul] at h1
    have h2 : (k : Int) * (4 * (k : Int) ^ 2 + 3) = (k : Int) * (4 * (k : Int) ^ 2 + 1) + 2 * (k : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_comm (k : Int) 3, Int.mul_comm (k : Int) 1]; omega
    omega
  have hhi : (-(k : Int) + 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) + 4 * (k : Int) ^ 2 ≤
      (k : Int) * (4 * (k : Int) ^ 2 + 3) := by
    have h1 := Int.mul_le_mul_of_nonneg_right (a := -(k : Int) + 2 * (j : Int)) (b := (k : Int) - 2) (by omega) hpos
    have h2 : ((k : Int) - 2) * (4 * (k : Int) ^ 2 + 1) + 4 * (k : Int) ^ 2 =
        (k : Int) * (4 * (k : Int) ^ 2 + 3) - (4 * (k : Int) ^ 2 + 2 * (k : Int) + 2) := by
      rw [Int.sub_mul, Int.mul_add (k : Int), Int.mul_add (k : Int), Int.mul_add 2,
          Int.mul_comm (k : Int) 3, Int.mul_comm (k : Int) 1]; omega
    omega
  exact int_max_eq_left (natAbs_le_of_bounds _ _ hlo hhi)

theorem sqNormFam_BT (k j : Nat) (hk : 1 ≤ k) (hj : j < k) :
    sqNormFam k (ptBT k j) = (k : Int) * (4 * (k : Int) ^ 2 + 3) := by
  simp only [sqNormFam, ptBT]
  have hki : (1 : Int) ≤ k := by omega
  have hji0 : (0 : Int) ≤ j := by omega
  have hjik : (j : Int) ≤ (k : Int) - 1 := by omega
  have hu : 2 * (k : Int) * ((k : Int) * (2 * (k : Int) - 1) - 4 * (k : Int) * (j : Int) - 2 * (k : Int)) +
      ((k : Int) * (2 * (k : Int) + 1) - 2 * (j : Int)) =
      ((k : Int) - 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) - 4 * (k : Int) ^ 2 := by
    have h0 := norm_alg_uT (k : Int) (j : Int)
    rw [int_sq_eq] at h0 ⊢
    rw [Int.mul_sub (2 * (k : Int))]
    have h4 : 2 * (k : Int) * (2 * (k : Int)) = 4 * ((k : Int) * (k : Int)) := by
      rw [Int.mul_assoc, int_mul_comm3 (k : Int) 2 (k : Int), ← Int.mul_assoc]; rfl
    omega
  have hv : -((k : Int) * (2 * (k : Int) - 1) - 4 * (k : Int) * (j : Int) - 2 * (k : Int)) +
      2 * (k : Int) * ((k : Int) * (2 * (k : Int) + 1) - 2 * (j : Int)) =
      (k : Int) * (4 * (k : Int) ^ 2 + 3) := by
    have h0 := norm_alg_vT (k : Int) (j : Int)
    have h1 : (k : Int) * (4 * (k : Int) ^ 2 + 3) = (k : Int) * (4 * (k : Int) ^ 2 + 1) + 2 * (k : Int) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_comm (k : Int) 3, Int.mul_comm (k : Int) 1]; omega
    omega
  rw [hu, hv]
  have hpos := int_4k2_add_1_nonneg (k : Int)
  have hM : 0 ≤ (k : Int) * (4 * (k : Int) ^ 2 + 3) := Int.mul_nonneg (by omega) (int_4k2_add_3_nonneg (k : Int))
  rw [natAbs_of_nonneg _ hM]
  have h4k2 : 0 ≤ 4 * (k : Int) ^ 2 := by rw [int_sq_eq]; have h0 := int_sq_nonneg (k : Int); omega
  have hlo : -((k : Int) * (4 * (k : Int) ^ 2 + 3)) ≤
      ((k : Int) - 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) - 4 * (k : Int) ^ 2 := by
    have h1 := Int.mul_le_mul_of_nonneg_right (a := -(k : Int) + 2) (b := (k : Int) - 2 * (j : Int)) (by omega) hpos
    have h2 : (-(k : Int) + 2) * (4 * (k : Int) ^ 2 + 1) - 4 * (k : Int) ^ 2 =
        -((k : Int) * (4 * (k : Int) ^ 2 + 3)) + (4 * (k : Int) ^ 2 + 2 * (k : Int) + 2) := by
      rw [Int.add_mul, Int.neg_mul, Int.mul_add (k : Int), Int.mul_add (k : Int), Int.mul_add 2,
          Int.mul_comm (k : Int) 3, Int.mul_comm (k : Int) 1]; omega
    omega
  have hhi : ((k : Int) - 2 * (j : Int)) * (4 * (k : Int) ^ 2 + 1) - 4 * (k : Int) ^ 2 ≤
      (k : Int) * (4 * (k : Int) ^ 2 + 3) := by
    have h1 := Int.mul_le_mul_of_nonneg_right (a := (k : Int) - 2 * (j : Int)) (b := (k : Int)) (by omega) hpos
    have h2 : (k : Int) * (4 * (k : Int) ^ 2 + 1) - 4 * (k : Int) ^ 2 =
        (k : Int) * (4 * (k : Int) ^ 2 + 3) - (4 * (k : Int) ^ 2 + 2 * (k : Int)) := by
      rw [Int.mul_add (k : Int), Int.mul_add (k : Int), Int.mul_comm (k : Int) 3, Int.mul_comm (k : Int) 1]; omega
    omega
  exact int_max_eq_right (natAbs_le_of_bounds _ _ hlo hhi)

theorem fam_sqNorm_A (k : Nat) (hk : 1 ≤ k) :
    ∀ p ∈ A_fam k, sqNormFam k p = (k : Int) * (4 * (k : Int) ^ 2 + 1) := by
  intro p hp
  simp only [A_fam, listAR, listAT, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨q, ⟨j, hj, rfl⟩, rfl⟩) | ⟨q, ⟨j, hj, rfl⟩, rfl⟩
  · exact sqNormFam_AR k j hk hj
  · exact sqNormFam_AT k j hk hj
  · rw [sqNormFam_neg]; exact sqNormFam_AR k j hk hj
  · rw [sqNormFam_neg]; exact sqNormFam_AT k j hk hj

theorem fam_sqNorm_B (k : Nat) (hk : 1 ≤ k) :
    ∀ p ∈ B_fam k, sqNormFam k p = (k : Int) * (4 * (k : Int) ^ 2 + 3) := by
  intro p hp
  simp only [B_fam, listBR, listBT, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨q, ⟨j, hj, rfl⟩, rfl⟩) | ⟨q, ⟨j, hj, rfl⟩, rfl⟩
  · exact sqNormFam_BR k j hk hj
  · exact sqNormFam_BT k j hk hj
  · rw [sqNormFam_neg]; exact sqNormFam_BR k j hk hj
  · rw [sqNormFam_neg]; exact sqNormFam_BT k j hk hj

/-- Universal Infinite Integer Family Theorem:
    For EVERY integer k >= 1 (cross-ratio chi = 1 + k^2, including ALL Gardner-McMullen
    uniqueness quadruples k >= 2), the rotated square
    K_k = {max(|2kx+y|, |-x+2ky|) <= k*(4k^2+2)} (and its convex lattice set K_k ∩ Z^2)
    is NOT representable by ANY four ridge functions f_1..f_4 along
    V(k) = {(1,0), (0,1), (k,1), (-1,k)} into ANY ordered additive commutative group G. -/
theorem infinite_family_nonadditive (k : Nat) (hk : 1 ≤ k) {G : Type} [OrderedAddCommGroup G]
    (f1 f2 f3 f4 : Int → G)
    (hRep : ∀ p : Int × Int,
      (sqNormFam k p ≤ (k : Int) * (4 * (k : Int) ^ 2 + 2) →
        OrderedAddCommGroup.le OrderedAddCommGroup.zero
          (ridgeSum4 proj1 proj2 (proj3 k) (proj4 k) f1 f2 f3 f4 p)) ∧
      ((k : Int) * (4 * (k : Int) ^ 2 + 2) < sqNormFam k p →
        OrderedAddCommGroup.lt
          (ridgeSum4 proj1 proj2 (proj3 k) (proj4 k) f1 f2 f3 f4 p)
          OrderedAddCommGroup.zero)) :
    False := by
  have hBne : B_fam k ≠ [] := by
    intro hnil
    have hmem : ptBR k 0 ∈ B_fam k := by
      simp only [B_fam, listBR, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl ⟨0, hk, rfl⟩))
    rw [hnil] at hmem
    exact (List.not_mem_nil hmem)
  apply switching_obstruction (A_fam k) (B_fam k) proj1 proj2 (proj3 k) (proj4 k)
    hBne (fam_perm1 k) (fam_perm2 k) (fam_perm3 k hk) (fam_perm4 k hk) f1 f2 f3 f4
  · intro a ha
    have hA := fam_sqNorm_A k hk a ha
    apply (hRep a).1
    rw [hA]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  · intro b hb
    have hB := fam_sqNorm_B k hk b hb
    apply (hRep b).2
    rw [hB]
    exact Int.mul_lt_mul_of_pos_left (by omega) (by omega)

/-! ## Section 6: Positive Contrast -- Aligned Squares and Disks ARE V_4-Additive -/

/-- The axis-aligned square max(|x|, |y|) <= R is V_4-additive (using only v_1, v_2). -/
theorem aligned_square_0_additive (R : Nat) :
    ∃ f1 f2 f3 f4 : Int → Int, ∀ p : Int × Int,
      (max (Int.natAbs p.1) (Int.natAbs p.2) ≤ R ↔
        0 ≤ ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p) := by
  refine ⟨(fun x => if Int.natAbs x ≤ R then 0 else -1),
          (fun y => if Int.natAbs y ≤ R then 0 else -1),
          (fun _ => 0), (fun _ => 0), ?_⟩
  intro p
  simp only [ridgeSum4, proj1, proj2, OrderedAddCommGroup.add]
  rcases Decidable.em (p.1.natAbs ≤ R) with h1 | h1 <;>
    rcases Decidable.em (p.2.natAbs ≤ R) with h2 | h2
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h => by omega, fun h => by omega⟩

/-- The 45-degree diamond |x| + |y| <= R is V_4-additive (using only v_1, v_2). -/
theorem aligned_square_45_additive (R : Nat) :
    ∃ f1 f2 f3 f4 : Int → Int, ∀ p : Int × Int,
      (Int.natAbs p.1 + Int.natAbs p.2 ≤ R ↔
        0 ≤ ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p) := by
  refine ⟨(fun x => (R : Int) - Int.ofNat (Int.natAbs x)),
          (fun y => -Int.ofNat (Int.natAbs y)),
          (fun _ => 0), (fun _ => 0), ?_⟩
  intro p
  simp only [ridgeSum4, proj1, proj2, OrderedAddCommGroup.add]
  change p.1.natAbs + p.2.natAbs ≤ R ↔ 0 ≤ ((R : Int) - (p.1.natAbs : Int) + -(p.2.natAbs : Int)) + (0 + 0)
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- The arctan(1/2)-aligned square max(|2x+y|, |-x+2y|) <= R is V_4-additive (using v_3, v_4). -/
theorem aligned_square_v34_additive (R : Nat) :
    ∃ f1 f2 f3 f4 : Int → Int, ∀ p : Int × Int,
      (max (Int.natAbs (2 * p.1 + p.2)) (Int.natAbs (-p.1 + 2 * p.2)) ≤ R ↔
        0 ≤ ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p) := by
  refine ⟨(fun _ => 0), (fun _ => 0),
          (fun u => if Int.natAbs u ≤ R then 0 else -1),
          (fun v => if Int.natAbs v ≤ R then 0 else -1), ?_⟩
  intro p
  simp only [ridgeSum4, proj3, proj4, OrderedAddCommGroup.add]
  rcases Decidable.em ((2 * p.1 + p.2).natAbs ≤ R) with h1 | h1 <;>
    rcases Decidable.em ((-p.1 + 2 * p.2).natAbs ≤ R) with h2 | h2
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · simp only [h1, h2, ↓reduceIte]
    exact ⟨fun h => by omega, fun h => by omega⟩

/-- The Euclidean disk x^2 + y^2 <= R is V_4-additive (using only v_1, v_2). -/
theorem disk_additive (R : Int) :
    ∃ f1 f2 f3 f4 : Int → Int, ∀ p : Int × Int,
      (p.1 * p.1 + p.2 * p.2 ≤ R ↔
        0 ≤ ridgeSum4 proj1 proj2 (proj3 2) (proj4 2) f1 f2 f3 f4 p) := by
  refine ⟨(fun x => R - x * x), (fun y => -(y * y)), (fun _ => 0), (fun _ => 0), ?_⟩
  intro p
  simp only [ridgeSum4, proj1, proj2, OrderedAddCommGroup.add]
  exact ⟨fun h => by omega, fun h => by omega⟩

/-! ## Section 7: Structural Barriers -- 90-Degree 4+4 Minimality & Degree-3 Moment Vanishing -/

private theorem int_mul_eq_zero_iff (a b : Int) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  exact Int.mul_eq_zero.mp h

/-- Exact 90-degree symmetric minimality for all t >= 2:
    If the 90-degree orbit A = {+-(x,y), +-(-y,x)} and its reflection B = {+-(x,-y), +-(y,x)}
    have matching squares of v_3 = (t, 1) projections, then x = 0, y = 0, x = y, or x = -y,
    so A and B coincide rather than forming a disjoint 4+4 switching pair. -/
theorem no_90deg_4plus4_switching (t x y : Int) (ht : 2 ≤ t)
    (hmatch : (t * x + y) * (t * x + y) = (t * x - y) * (t * x - y) ∨
              (t * x + y) * (t * x + y) = (x + t * y) * (x + t * y)) :
    x = 0 ∨ y = 0 ∨ x = y ∨ x = -y := by
  rcases hmatch with h1 | h2
  · have hdiff : (4 * t) * (x * y) = 0 := by
      have hexp : (t * x + y) * (t * x + y) - (t * x - y) * (t * x - y) = (4 * t) * (x * y) := by
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have c1 : y * (t * x) = t * (x * y) := by rw [Int.mul_comm y (t * x), Int.mul_assoc]
        rw [c1]; omega
      omega
    rcases int_mul_eq_zero_iff (4 * t) (x * y) hdiff with h4t | hxy
    · omega
    · rcases int_mul_eq_zero_iff x y hxy with hx | hy
      · exact Or.inl hx
      · exact Or.inr (Or.inl hy)
  · have hdiff : (t * t - 1) * ((x - y) * (x + y)) = 0 := by
      have hexp : (t * x + y) * (t * x + y) - (x + t * y) * (x + t * y) =
          (t * t - 1) * ((x - y) * (x + y)) := by
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
        have c1 : x * (t * x) = t * (x * x) := by rw [int_mul_comm3]
        have c2 : x * (t * y) = t * (x * y) := by rw [int_mul_comm3]
        have c3 : y * (t * x) = t * (x * y) := by rw [Int.mul_comm y (t * x), Int.mul_assoc]
        have c4 : y * (t * y) = t * (y * y) := by rw [int_mul_comm3]
        have c5 : t * (x * (t * x)) = t * (t * (x * x)) := by rw [c1]
        have c6 : t * (y * (t * y)) = t * (t * (y * y)) := by rw [c4]
        have c7 : y * x = x * y := Int.mul_comm y x
        rw [c2, c3, c5, c6, c7]; omega
      omega
    have ht2 : 4 ≤ t * t := Int.mul_le_mul ht ht (by omega) (by omega)
    rcases int_mul_eq_zero_iff (t * t - 1) ((x - y) * (x + y)) hdiff with htt | hxy
    · omega
    · rcases int_mul_eq_zero_iff (x - y) (x + y) hxy with hsub | hadd
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

def momentSum (pts : List (Int × Int)) (a b : Nat) : Int :=
  listSum (pts.map (fun p => p.1 ^ a * p.2 ^ b))

/-- Exact degree <= 3 moment vanishing and strict degree-4 separation on (A_dg, B_dg). -/
theorem moment_vanishing_deg3_dg :
    (∀ a b : Nat, a + b ≤ 3 → momentSum A_dg a b = momentSum B_dg a b) ∧
    listSum (A_dg.map (fun p => (4 * p.1 + p.2) ^ 4 + (-p.1 + 4 * p.2) ^ 4)) <
    listSum (B_dg.map (fun p => (4 * p.1 + p.2) ^ 4 + (-p.1 + 4 * p.2) ^ 4)) := by
  constructor
  · intro a b hab
    match a, b with
    | 0, 0 => rfl
    | 1, 0 => rfl
    | 0, 1 => rfl
    | 2, 0 => rfl
    | 1, 1 => rfl
    | 0, 2 => rfl
    | 3, 0 => rfl
    | 2, 1 => rfl
    | 1, 2 => rfl
    | 0, 3 => rfl
    | a + 4, _ => omega
    | _, b + 4 => omega
    | a + 1, b + 3 => omega
    | a + 2, b + 2 => omega
    | a + 3, b + 1 => omega
  · decide

end DauratGardner
