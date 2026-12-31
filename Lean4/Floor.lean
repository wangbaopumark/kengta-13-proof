import Std
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- MT0. Row-major, p = 13*y + x. The accompanying audit checks the 169 cells.
def tiles : Array Nat := #[
   27,  32, 205,   0,   1,  86,  90, 229,  86,   1,  27,  49,  28,
    1,   1,   0,   0,   1,   1,  86, 245,  32,  29,   1, 209,   1,
   34,   0, 217,   0,  47,   1,  27,   1, 221,   0,   0,   0,  31,
    0,   1,   1,   1,   1,   1,  27,   1,  47,   1, 202,   0,   1,
  221, 226,  28,  27,   1,  33, 211,   0,   1,   1,   0,   1,  28,
   31,   0,   1,   1,   1,   1,   1,   0,   1, 210,  27, 209,  32,
   28, 203,   0, 226,  32,  49,   1, 205,   0,  32,   1,  29,   1,
    1,   1,   1, 209,   1,   1,   1,   0,   1,   1,   1, 226,  27,
  210,  27,   1,  32,  29,   1,  47,   0,  28,   1,   1,   0,   1,
   32,   1,   0, 221,   1,   1,   1,   1,   1,   0,   0,   0,   0,
   49, 205,   0,   0, 203,   0,  45, 202,   0,   0, 210,   0,   0,
    1,   0,   1,   1,  47,  27,  49,   1, 226,   1,  28,   1,   1,
   27, 202,   0,  31,   1,   1,   0,   1,  49,  32, 217,  31,   0]
def tile (p : Nat) := tiles[p]?.getD 86

def nextCell (p d : Nat) : Nat :=
  if d = 0 then if p < 13 then 169 else p-13
  else if d = 1 then if p%13 = 12 then 169 else p+1
  else if d = 2 then p+13
  else if p%13 = 0 then 169 else p-1

abbrev Has (x p : Nat) : Prop := Nat.testBit x p = true
abbrev BitSub (x y : Nat) : Prop := ∀ p, Has x p → Has y p
infix:50 " ⊑ " => BitSub
def inside (x y : Nat) : Bool := x &&& y == x
def flag (p : Nat) := 1 <<< p
def mark (x p : Nat) := x ||| flag p

theorem inside_ok {x y : Nat} : inside x y = true ↔ x ⊑ y := by
  unfold inside
  rw [beq_iff_eq]
  constructor
  · intro e p h
    have r := congrArg (fun n => Nat.testBit n p) e
    change (x &&& y).testBit p = x.testBit p at r
    rw [Nat.testBit_and, h, Bool.true_and] at r
    exact r
  · intro h
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and]
    cases he : x.testBit p with
    | false => rfl
    | true => exact h p he

theorem subSelf (x : Nat) : x ⊑ x := fun _ h => h
theorem via {x y z : Nat} (a : x ⊑ y) (b : y ⊑ z) : x ⊑ z := fun p h => b p (a p h)
theorem zeroSub (x : Nat) : 0 ⊑ x := by intro p h; simp [Has] at h
theorem inOr {x y p : Nat} : Has (x ||| y) p ↔ Has x p ∨ Has y p := by
  simp [Has,Nat.testBit_or]
theorem leftSub (x y : Nat) : x ⊑ x ||| y := fun _ h => inOr.mpr (.inl h)
theorem rightSub (x y : Nat) : y ⊑ x ||| y := fun _ h => inOr.mpr (.inr h)
theorem unionSub {x y z : Nat} (a : x ⊑ z) (b : y ⊑ z) : (x ||| y) ⊑ z := by
  intro p hp
  exact (inOr.mp hp).elim (a p) (b p)
theorem marked {x i p : Nat} : Has (mark x i) p ↔ Has x p ∨ i = p := by
  simp [mark,inOr,flag,Has,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
theorem markSub (x p : Nat) : x ⊑ mark x p := leftSub _ _
theorem markBound {x y p : Nat} (a : x ⊑ y) (b : Has y p) : mark x p ⊑ y := by
  intro i h
  rcases marked.mp h with h | rfl
  · exact a i h
  · exact b

def cells (t : Nat) := (List.range 169).filter (fun p => tile p == t)
def count (c : Nat) (ps : List Nat) := (ps.filter (fun i => c.testBit i)).length
def qty (c t : Nat) := count c (cells t)
def atk (c : Nat) := 10 + qty c 27
def defn (c : Nat) := 10 + qty c 28
def gems (c : Nat) := qty c 29
def axes (c : Nat) := qty c 47
def bombs (c : Nat) := qty c 49
def income (c : Nat) := 200 + 25*qty c 31 + 75*qty c 32 + 18*qty c 33 + 178*qty c 34
theorem qtyMono {x y : Nat} (h : x ⊑ y) (t : Nat) : qty x t ≤ qty y t := by
  unfold qty count
  induction cells t with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have e := h i
    unfold Has at e
    simp only [List.filter_cons]
    by_cases q : x.testBit i = true
    · simp only [q, e q, if_true, List.length_cons]; omega
    · split <;> split <;> simp_all <;> omega

theorem atkMono {x y : Nat} (h : x ⊑ y) : atk x ≤ atk y := Nat.add_le_add_left (qtyMono h _) _
theorem defMono {x y : Nat} (h : x ⊑ y) : defn x ≤ defn y := Nat.add_le_add_left (qtyMono h _) _
theorem gemMono {x y : Nat} (h : x ⊑ y) : gems x ≤ gems y := qtyMono h _
theorem axeMono {x y : Nat} (h : x ⊑ y) : axes x ≤ axes y := qtyMono h _
theorem bombMono {x y : Nat} (h : x ⊑ y) : bombs x ≤ bombs y := qtyMono h _
theorem payMono {x y : Nat} (h : x ⊑ y) : income x ≤ income y := by
  have a := qtyMono h 31
  have b := qtyMono h 32
  have c := qtyMono h 33
  have d := qtyMono h 34
  unfold income
  omega

end Keng
