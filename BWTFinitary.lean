/-!
# Finitary checks for the BWT order-one gap witness

The file uses Lean's own kernel and Init only. It checks the complete
5121-entry stable-rank permutation and the finite entropy witnesses.
The analytic results for general texts are not claimed here.
-/
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000
-- The exact entropy certificates compare finite integer powers.
set_option exponentiation.threshold 12500

namespace BWTFinitary

/-- 0 is the unique marker; 1 and 2 represent the two binary symbols. -/
def rawSymbol (i : Nat) : Nat :=
  if i = 0 then 0
  else if i ≤ 4864 then 1
  else if i < 4993 then 1 + (i - 4865) % 2
  else 2 - (i - 4993) % 2

def rawRank (i : Nat) : Nat :=
  if i ≤ 4864 then i
  else
    let j := i - 4865
    let z := if j ≤ 128 then (j + 1) / 2 else 64 + (j - 128) / 2
    if rawSymbol i = 1 then 4865 + z else 4993 + j - z

def repair (i : Nat) : Nat :=
  if i = 4871 then 4872 else if i = 4872 then 4871
  else if i = 4875 then 4876 else if i = 4876 then 4875
  else if i = 4877 then 4878 else if i = 4878 then 4877
  else if i = 4973 then 4974 else if i = 4974 then 4973
  else i

def afterBubble (i : Nat) : Nat :=
  if i = 0 then 4866 else if i ≤ 4866 then i - 1 else i

def originalIndex (i : Nat) : Nat := afterBubble (repair i)
def lastSymbol (i : Nat) : Nat := rawSymbol (originalIndex i)
def lf (i : Nat) : Nat := rawRank (originalIndex i)

def firstSymbol (i : Nat) : Nat :=
  if i = 0 then 0 else if i ≤ 4992 then 1 else 2

def rankScan : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, z, b, o => z == 1 && b == 4992 && o == 128
  | n + 1, i, z, b, o =>
    let x := lastSymbol i
    if x = 0 then
      lf i == z && rankScan n (i + 1) (z + 1) b o
    else if x = 1 then
      lf i == 1 + b && rankScan n (i + 1) z (b + 1) o
    else
      x == 2 && lf i == 4993 + o && rankScan n (i + 1) z b (o + 1)

theorem verified_rank_scan : rankScan 5121 0 0 0 0 = true := by decide

/-- The Boolean recursion verifies no earlier return to the start, then a return. -/
def firstReturn (start : Nat) : Nat → Nat → Bool
  | 0, i => i == start
  | n + 1, i => (i != start) && i < 5121 && firstReturn start n (lf i)

theorem verified_full_orbit : firstReturn 1 5120 (lf 1) = true := by decide

def contextCount (follower predecessor : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc =>
    let inc := if firstSymbol i = follower && lastSymbol i = predecessor then 1 else 0
    contextCount follower predecessor n (i + 1) (acc + inc)

theorem verified_context_table :
    contextCount 1 1 5121 0 0 = 4928 ∧
    contextCount 1 2 5121 0 0 = 63 ∧
    contextCount 2 1 5121 0 0 = 64 ∧
    contextCount 2 2 5121 0 0 = 64 ∧
    contextCount 0 2 5121 0 0 = 1 ∧
    contextCount 1 0 5121 0 0 = 1 := by decide

def binarySymbol (i : Nat) : Nat := lastSymbol (if i = 0 then 0 else i + 1)
def switchCount : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc =>
    let inc := if binarySymbol i = binarySymbol (i + 1) then 0 else 1
    switchCount n (i + 1) (acc + inc)

theorem verified_switch_count :
    lastSymbol 1 = 0 ∧ switchCount 5119 0 0 = 247 := by decide

/-- Grouping by followers, the backward-context strict 196-bit gap. -/
theorem verified_integer_gap :
    2^452 * (247^247 * 4873^4873 * 4991^9982)
      < (5120^5120 * 4928^9856 * 63^126 : Nat) := by decide


/-- Grouping by predecessors, the other common finite H1 convention. -/
theorem verified_forward_gap :
    (247^247 * 4873^4873 * 4992^9984 * 127^254 : Nat)
      < 2^1351 * (5120^5120 * 4928^9856 * 63^126) := by decide

theorem verified_log_brackets :
    2^12321 ≤ (5120^1000 : Nat) ∧ (5120^1000 : Nat) < 2^12322 ∧
    2^12266 ≤ (4928^1000 : Nat) ∧ (4928^1000 : Nat) < 2^12267 ∧
    2^5977 ≤ (63^1000 : Nat) ∧ (63^1000 : Nat) < 2^5978 ∧
    2^7948 ≤ (247^1000 : Nat) ∧ (247^1000 : Nat) < 2^7949 ∧
    2^12250 ≤ (4873^1000 : Nat) ∧ (4873^1000 : Nat) < 2^12251 ∧
    2^12285 ≤ (4991^1000 : Nat) ∧ (4991^1000 : Nat) < 2^12286 := by decide

#print axioms verified_rank_scan
#print axioms verified_full_orbit
#print axioms verified_context_table
#print axioms verified_switch_count
#print axioms verified_integer_gap
#print axioms verified_log_brackets
#print axioms verified_forward_gap


/-- Count a decidable property in a finite row sequence. -/
def counted (P : Nat → Prop) [DecidablePred P] : List Nat → Nat
  | [] => 0
  | x :: xs => (if P x then 1 else 0) + counted P xs

theorem counted_append (P : Nat → Prop) [DecidablePred P] (xs ys : List Nat) :
    counted P (xs ++ ys) = counted P xs + counted P ys := by
  induction xs with
  | nil => simp [counted]
  | cons x xs ih => simp [counted, ih, Nat.add_assoc]

/-- LF image of the symbol at the indicated split of the last column. -/
def stableRank (before : List Nat) (symbol : Nat) (after : List Nat) : Nat :=
  counted (· < symbol) (before ++ symbol :: after) + counted (· = symbol) before

theorem adjacent_left_rank (before after : List Nat) (a b : Nat) (h : a ≠ b) :
    stableRank before a (b :: after) = stableRank (before ++ [b]) a after := by
  simp [stableRank, counted_append, counted, Ne.symm h,
        Nat.add_comm, Nat.add_left_comm]

theorem adjacent_right_rank (before after : List Nat) (a b : Nat) (h : a ≠ b) :
    stableRank (before ++ [a]) b after = stableRank before b (a :: after) := by
  simp [stableRank, counted_append, counted, h,
        Nat.add_comm, Nat.add_left_comm]

theorem rank_before_adjacent (before middle after : List Nat) (x a b : Nat) :
    stableRank before x (middle ++ a :: b :: after) =
      stableRank before x (middle ++ b :: a :: after) := by
  simp [stableRank, counted_append, counted,
        Nat.add_comm, Nat.add_left_comm]

theorem rank_after_adjacent (before middle after : List Nat) (x a b : Nat) :
    stableRank (before ++ a :: b :: middle) x after =
      stableRank (before ++ b :: a :: middle) x after := by
  simp [stableRank, counted_append, counted,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- A directed path specified by the start, interior list, and end. -/
def walk {α : Type} (f : α → α) : α → List α → α → Prop
  | x, [], y => f x = y
  | x, z :: zs, y => f x = z ∧ walk f z zs y

theorem walk_append {α : Type} (f : α → α) (xs ys : List α) (a b c : α)
    (p : walk f a xs b) (q : walk f b ys c) :
    walk f a (xs ++ b :: ys) c := by
  induction xs generalizing a with
  | nil => exact ⟨p, q⟩
  | cons s ss ih => exact ⟨p.1, ih s p.2⟩

theorem walk_congr {α : Type} (f g : α → α) (xs : List α) (a b : α)
    (same : ∀ x, x ∈ a :: xs → f x = g x) (p : walk f a xs b) :
    walk g a xs b := by
  induction xs generalizing a with
  | nil => exact (same a (by simp)).symm.trans p
  | cons s ss ih =>
    exact ⟨(same a (by simp)).symm.trans p.1,
      ih s (fun x hx => same x (List.mem_cons_of_mem a hx)) p.2⟩

def exchangeOut {α : Type} [DecidableEq α] (f : α → α) (a b i : α) : α :=
  if i = a then f b else if i = b then f a else f i

theorem merge_cycle_paths {α : Type} [DecidableEq α] (f : α → α)
    (a b : α) (ab : a ≠ b) (xs ys : List α)
    (pa : walk f a xs a) (pb : walk f b ys b)
    (outsideX : ∀ i, i ∈ xs → i ≠ a ∧ i ≠ b)
    (outsideY : ∀ i, i ∈ ys → i ≠ a ∧ i ≠ b) :
    walk (exchangeOut f a b) a (ys ++ b :: xs) a := by
  let g := exchangeOut f a b
  have ga : g a = f b := by simp [g, exchangeOut]
  have gb : g b = f a := by simp [g, exchangeOut, Ne.symm ab]
  have redirect (u v : α) (zs : List α) (gv : g u = f v)
      (pv : walk f v zs v) (off : ∀ i, i ∈ zs → i ≠ a ∧ i ≠ b) :
      walk g u zs v := by
    cases zs with
    | nil => exact gv.trans pv
    | cons z rest =>
      refine ⟨gv.trans pv.1, walk_congr f g rest z v ?_ pv.2⟩
      intro i hi
      have hh := off i hi
      simp [g, exchangeOut, hh.1, hh.2]
  exact walk_append g ys xs a b a (redirect a b ys ga pb outsideY)
    (redirect b a xs gb pa outsideX)

#print axioms adjacent_left_rank
#print axioms adjacent_right_rank
#print axioms rank_before_adjacent
#print axioms rank_after_adjacent
#print axioms merge_cycle_paths

end BWTFinitary
