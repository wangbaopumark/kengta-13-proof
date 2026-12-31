import Envelope
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- The universal combat request covers every possible time of taking
-- green gems. If it is too optimistic the witness uses the detailed list.
def lowJ (r : Row) (p : Nat) := if tile p = 221 then r.minQ else gems r.area

def bargain (r : Row) (p : Nat) : Row :=
  {grow r p with cost := r.cost + fee r p (lowJ r p)}

theorem bargain_low {r : Row} {p j : Nat} (lo : r.minQ ≤ j) (hi : j ≤ gems r.area) :
    fee r p (lowJ r p) ≤ fee r p j := by
  unfold lowJ fee
  split
  · rename_i g
    simp only [price,bill,if_pos g]
    omega
  · exact shieldDiscount ‹_› hi

theorem bargain_covers {r : Row} {p j : Nat} (lo : r.minQ ≤ j) (hi : j ≤ gems r.area)
    (h0 : r.hate = 0) : Covers (bargain r p) (combatNext r p j) :=
  ⟨subSelf _,Nat.add_le_add_left (bargain_low lo hi) _, Nat.le_refl _,Nat.le_refl _,
   by change r.hate ≤ _; rw [h0]; exact Nat.zero_le _,lo⟩

theorem Covers.trans {t r u : Row} (h : Covers t r) (g : Covers r u) :
    Covers t u :=
  ⟨via g.area h.area,Nat.le_trans h.cost g.cost,Nat.le_trans h.dug g.dug,
   Nat.le_trans h.usedB g.usedB,Nat.le_trans h.hate g.hate,Nat.le_trans h.minQ g.minQ⟩

-- Share the six totals in all obligations for this row.
structure Totals where
  a : Nat
  d : Nat
  q : Nat
  hp : Nat
  n : Nat
  b : Nat

def totals (x : Nat) : Totals :=
  ⟨10+count x (cells 27),10+count x (cells 28),count x (cells 29),
   200+25*count x (cells 31)+75*count x (cells 32)+18*count x (cells 33)+178*count x (cells 34),
   count x (cells 47),count x (cells 49)⟩

def testFight (r : Row) (v : Totals) (p j : Nat) (detail : Bool) : List Row :=
  let c := r.cost + price (tile p) v.a v.d j r.hate
  if c < v.hp then
    if detail then [{grow r p with cost := c, hate := angry (tile p) r.hate, minQ := j}]
    else [{grow r p with cost := c}]
  else []

def tests (r : Row) (v : Totals) (fine : Bool) (p : Nat) : List Row :=
  if r.area.testBit p then
    (if r.usedB < v.b then [bombNext r p] else []) ++
    (if canTry (tile p) v.a then
       if fine || r.hate != 0 then
         (List.range (v.q+1)).flatMap fun j =>
           if r.minQ ≤ j then testFight r v p j true else []
       else testFight r v p (if tile p = 221 then r.minQ else v.q) false
     else [])
  else []

def requests (r : Row) (v : Totals) (fine : Bool) : List Row :=
  (if r.area.testBit 20 && 19 ≤ v.a then [grow r 20] else []) ++
  (if r.dug < v.n then ((cells 1).filter (fun p => r.area.testBit p)).map (wallNext r) else []) ++
  foes.flatMap (tests r v fine)

def Priced (r : Row) (v : Totals) : Bool :=
  let limit := r.cost + price 245 v.a v.d v.q 0 + price 229 v.a v.d v.q 0
  v.a < 19 || v.hp ≤ limit+12 ||
    (v.hp ≤ limit+13 && r.area == tightMask && r.cost == 680 && r.dug == 4 && r.usedB == 5)

theorem price_ok {r : Row} (h : Priced r (totals r.area) = true) (a : 19 ≤ atk r.area) :
    Bound r := by
  let total := r.cost + red r.area + black r.area
  change (decide (atk r.area < 19) || decide (income r.area ≤ total+12) ||
    (decide (income r.area ≤ total+13) && r.area == tightMask && r.cost == 680 &&
    r.dug == 4 && r.usedB == 5)) = true at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  change income r.area ≤ total + 13 ∧ (total + 13 ≤ income r.area → Tight r)
  rcases h with (lt|le)|⟨⟨⟨⟨lt,eq⟩,l⟩,w⟩,b⟩
  · exact False.elim (Nat.not_lt.mpr a lt)
  · exact ⟨Nat.le_trans le (Nat.le_succ _), fun e =>
      False.elim (Nat.not_succ_le_self _ (Nat.le_trans e le))⟩
  · exact ⟨lt,fun _ => ⟨eq,l,w,b⟩⟩

theorem red_request {r : Row} {f : Bool} (v : Has r.area 20) (a : 19 ≤ atk r.area) :
    grow r 20 ∈ requests r (totals r.area) f := by
  unfold requests
  apply List.mem_append_left
  apply List.mem_append_left
  have a' : 19 ≤ (totals r.area).a := a
  simp [a',show r.area.testBit 20 = true from v]

theorem dig_request {r : Row} {f : Bool} {p : Nat} (w : p ∈ cells 1) (v : Has r.area p)
    (a : r.dug < axes r.area) : wallNext r p ∈ requests r (totals r.area) f := by
  unfold requests
  apply List.mem_append_left
  apply List.mem_append_right
  rw [if_pos (show r.dug < (totals r.area).n from a)]
  exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨w,v⟩,rfl⟩

theorem bomb_request {r : Row} {f : Bool} {p : Nat} (e : p ∈ foes) (v : Has r.area p)
    (a : r.usedB < bombs r.area) : bombNext r p ∈ requests r (totals r.area) f := by
  unfold requests
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨p,e,?_⟩
  unfold tests
  rw [if_pos v]
  apply List.mem_append_left
  rw [if_pos (show r.usedB < (totals r.area).b from a)]
  exact List.mem_singleton_self _

theorem combat_request {r : Row} {f : Bool} {p j : Nat} (e : p ∈ foes) (v : Has r.area p)
    (a : canTry (tile p) (atk r.area) = true) (lo : r.minQ ≤ j) (hi : j ≤ gems r.area)
    (pay : r.cost + fee r p j < income r.area) :
    ∃ u ∈ requests r (totals r.area) f, Covers u (combatNext r p j) := by
  have includeTest : ∀ u ∈ tests r (totals r.area) f p, u ∈ requests r (totals r.area) f := by
    intro u h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,e,h⟩)
  have a' : canTry (tile p) (totals r.area).a = true := a
  unfold tests at includeTest
  rw [if_pos v,if_pos a'] at includeTest
  by_cases q : (f || r.hate != 0) = true
  · rw [if_pos q] at includeTest
    refine ⟨combatNext r p j,includeTest _ (List.mem_append_right _ ?_),
       ⟨subSelf _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩⟩
    refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
    rw [if_pos lo]
    change combatNext r p j ∈ (if r.cost + fee r p j < income r.area then [combatNext r p j] else [])
    rw [if_pos pay]; exact List.mem_singleton_self _
  · rw [if_neg q] at includeTest
    have z : r.hate = 0 := by simp at q; exact q.2
    refine ⟨bargain r p,includeTest _ (List.mem_append_right _ ?_),bargain_covers lo hi z⟩
    have w := Nat.lt_of_le_of_lt (Nat.add_le_add_left (bargain_low lo hi (p:=p)) r.cost) pay
    change bargain r p ∈ (if r.cost + fee r p (lowJ r p) < income r.area then [bargain r p] else [])
    rw [if_pos w]; exact List.mem_singleton_self _

#print axioms price_ok
end Keng
