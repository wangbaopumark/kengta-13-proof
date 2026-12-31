import WireProof
open Keng
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Keng.Packed

variable {n p : Nat} {a : Pool} {r : Row}
def wallBill (r : Row) (s : Site) :=
  if r.area.testBit s.cell then [wallNext r s.cell] else []
theorem here {p x : Nat} (e : Nat.beq (Nat.land (sight p) x) (sight p) = true) :
    (x ||| sight p) ⊑ x :=
  unionSub (subSelf _) (inside_ok.mp (beq_iff_eq.mpr (Nat.beq_eq.mp e)))

theorem wall_ok (pos : 0 < n) (hr : inPool a n r) (p : Nat) :
    Justifies (inPool a n) (wallBill r (describe p)) (checkWord a n r (describe p)) := by
  unfold checkWord wallBill
  simp only [describe]
  cases v : r.area.testBit p
  · exact empty_ok _
  cases he : Nat.beq (Nat.land (sight p) r.area) (sight p)
  · exact direct_ok pos _ _
  exact ignored hr (s:=wallNext r p)
    ⟨here he,Nat.le_refl _,Nat.le_succ _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

def fightBill (r : Row) (v : Totals) (p : Nat) :=
  if canTry (tile p) v.a then testFight r v p (if tile p=221 then r.minQ else v.q) false else []
def oneHit (a : Pool) (n : Nat) (r : Row) (v : Totals) (p : Nat) (next : Run) : Run :=
  if canTry (tile p) v.a then
    let cost := r.cost + price (tile p) v.a v.d (if tile p=221 then r.minQ else v.q) r.hate
    if cost < v.hp then direct a n {grow r p with cost := cost} next else next
  else next

theorem oneHit_ok (pos : 0 < n) (a : Pool) (r : Row) (v : Totals) (p : Nat) :
    Justifies (inPool a n) (fightBill r v p) (oneHit a n r v p) := by
  unfold fightBill oneHit testFight
  simp only [Bool.false_eq_true, if_false]
  generalize (if tile p = 221 then r.minQ else v.q) = j
  split
  · split
    · exact direct_ok pos a _
    · exact empty_ok _
  · exact empty_ok _

theorem freeHit_ok (hr : inPool a n r) (v : Totals) (p : Nat)
    (eq : r.area ||| sight p ⊑ r.area) :
    Justifies (inPool a n) (fightBill r v p) (fun next => next) := by
  unfold fightBill testFight
  simp only [Bool.false_eq_true, if_false]
  generalize (if tile p = 221 then r.minQ else v.q) = j
  split
  · split
    · apply ignored hr
      exact ⟨eq,Nat.le_add_right _ _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    · exact empty_ok _
  · exact empty_ok _

theorem foe_ok (pos : 0 < n) (hr : inPool a n r) (h0 : r.hate = 0) (v : Totals) (p : Nat) :
    Justifies (inPool a n) (tests r v false p) (checkBeast a n r v (describe p)) := by
  unfold tests checkBeast
  have z : (false || r.hate != 0) = false := by simp [h0]
  simp only [describe,z,Bool.false_eq_true, if_false]
  cases vis : r.area.testBit p
  · exact empty_ok _
  cases eq : Nat.beq (Nat.land (sight p) r.area) (sight p)
  · by_cases b : r.usedB < v.b
    · simp only [b,if_true]
      exact both (direct_ok pos a (bombNext r p)) (oneHit_ok pos a r v p)
    · simp only [b,if_false,List.nil_append]
      exact oneHit_ok pos a r v p
  · have fg := freeHit_ok hr v p (here eq)
    by_cases b : r.usedB < v.b
    · simp only [b,if_true]
      exact both (ignored hr (s:=bombNext r p)
        ⟨here eq,Nat.le_refl _,Nat.le_refl _,Nat.le_succ _,Nat.le_refl _,Nat.le_refl _⟩) fg
    · simp only [b,if_false,List.nil_append]
      exact fg



theorem pack_opts {α : Type} (ps : List α) (f : α → Bool) (g : α → Row) :
    (ps.filter f).map g = ps.flatMap (fun i => if f i then [g i] else []) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : f p <;> simp [h,ih]

theorem uncovered (pos : 0 < n) (hr : inPool a n r) (h0 : r.hate = 0)
    (v : Totals) (k : Nat) (hb : checkBare a n r v k = true) :
    ∀ s ∈ requests r v false, Protected (inPool a n) s := by
  let fight := beasts.foldr (checkBeast a n r v) (fun _ => true)
  let more := if r.dug < v.n then rocks.foldr (checkWord a n r) fight else fight
  let redList := if r.area.testBit 20 && 19 ≤ v.a then [grow r 20] else []
  let digList := if r.dug < v.n then
    ((cells 1).filter (fun p => r.area.testBit p)).map (wallNext r) else []
  have redOk : Passes more ∧ ∀ s ∈ redList, Protected (inPool a n) s := by
    unfold checkBare at hb
    dsimp only at hb
    unfold redList
    split
    · rename_i h
      rw [if_pos h] at hb
      apply demand_ok pos hr (grow r 20) more
      rw [grow,red_view]
      exact ⟨k,hb⟩
    · rename_i h
      rw [if_neg h] at hb
      exact ⟨⟨k,hb⟩,by simp⟩
  have digOk : Passes fight ∧ ∀ s ∈ digList, Protected (inPool a n) s := by
    have ready := redOk.1
    unfold more at ready
    unfold digList
    split
    · rename_i h
      rw [if_pos h,rock_table, List.foldr_map] at ready
      rw [pack_opts]
      exact fold_ok (test:=fun p => checkWord a n r (describe p))
        (issues:=fun p => wallBill r (describe p)) (fun p _ => wall_ok pos hr p)
        fight ready
    · rename_i h
      rw [if_neg h] at ready
      exact ⟨ready,by simp⟩
  have monsters := digOk.1
  unfold fight at monsters
  rw [mob_table,List.foldr_map] at monsters
  have last := fold_ok (xs:=foes) (test:=fun p => checkBeast a n r v (describe p))
    (issues:=tests r v false) (fun p _ => foe_ok pos hr h0 v p) (fun _ => true) monsters
  intro s hs
  rcases List.mem_append.mp hs with earlier|e
  · exact (List.mem_append.mp earlier).elim (redOk.2 s) (digOk.2 s)
  · exact last.2 s e

end Keng.Packed
