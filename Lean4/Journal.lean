import Game
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

-- A journal records just the first removal of each obstacle. Its entries
-- are (cell, method, actual damage). Methods: 0 = dig, 1 = bomb, 2 = fight.
abbrev Act := Nat × Nat × Nat
abbrev Word := List Act
def obstacle (p : Nat) : Prop := tile p = 1 ∨ 200 ≤ tile p
instance (p : Nat) : Decidable (obstacle p) := by unfold obstacle; infer_instance

-- On a one-bit change these eight masks recover the eight bits of the index.
-- changed_pow checks this independently for all 169 positions.
def changedCell (d : Nat) : Nat :=
  (if d &&& 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa = 0 then 0 else 1) +
  (if d &&& 0xcccccccccccccccccccccccccccccccccccccccccc = 0 then 0 else 2) +
  (if d &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 = 0 then 0 else 4) +
  (if d &&& 0x100ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00 = 0 then 0 else 8) +
  (if d &&& 0xffff0000ffff0000ffff0000ffff0000ffff0000 = 0 then 0 else 16) +
  (if d &&& 0x1ff00000000ffffffff00000000ffffffff00000000 = 0 then 0 else 32) +
  (if d &&& 0xffffffffffffffff0000000000000000 = 0 then 0 else 64) +
  (if d &&& 0x1ffffffffff00000000000000000000000000000000 = 0 then 0 else 128)

theorem onBoard {p : Nat} (e : tile p ≠ 86) : p < 169 := by
  apply Nat.lt_of_not_le
  intro h
  have hs : tiles.size = 169 := by decide +kernel
  apply e
  rw [tile, Array.getElem?_eq_none (hs.symm ▸ h)]
  rfl

theorem changed_pow {p : Nat} (h : tile p ≠ 86) : changedCell (2^p) = p := by
  have t : ((List.range 169).all fun i => changedCell (2^i) == i) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp t p (List.mem_range.mpr (onBoard h)))

def entry (s u : Player) : Option Act :=
  let d := s.used ^^^ u.used
  let p := changedCell d
  if d ≠ 0 ∧ obstacle p then
    some (p, if s.digs < u.digs then 0 else if s.blown < u.blown then 1 else 2, u.spent - s.spent)
  else none

def record (a : Option Act) (w : Word) := a.elim w (fun e => e::w)
def observe (s : Player) : List Nat → Option (Player × Word)
  | [] => some (s,[])
  | k::ks => do
      let u ← step s k
      let (v,w) ← observe u ks
      return (v, record (entry s u) w)

def outcome (ks : List Nat) : Option (Nat × Word) := do
  let (u,w) ← observe initial ks
  if u.pos = 6 then return (life u,w) else none

variable {s u v : Player} {p : Nat} {ks : List Nat} {w : Word}

theorem observe_play (s : Player) (ks : List Nat) :
    (observe s ks).map Prod.fst = play s ks := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    rw [play, observe]
    cases step s k with
    | none => rfl
    | some t => simp [←ih t]; cases observe t ks <;> rfl

theorem logged (h : observe s ks = some (u,w)) : play s ks = some u := by
  rw [←observe_play,h];rfl

theorem sameScore (ks : List Nat) : (outcome ks).map Prod.fst = score ks := by
  unfold outcome score
  rw [←observe_play]
  cases observe initial ks with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,l⟩
    by_cases e : v.pos=6 <;> simp [e]

theorem noEntry (a : u.used = s.used) : entry s u = none := by simp [entry,a]

theorem flip (h : ¬ Has s.used p) : s.used ^^^ mark s.used p = 2^p := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold Has at h
  simp only [Nat.testBit_xor,mark,flag,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases eq : p=i
  · subst i; simp [h]
  · simp [eq]

theorem newEntry (h : ¬ Has s.used p) (a : u.used = mark s.used p) (o : obstacle p) :
    entry s u = some (p,if s.digs < u.digs then 0 else if s.blown < u.blown then 1 else 2,
      u.spent - s.spent) := by
  have b : tile p ≠ 86 := by unfold obstacle at o;omega
  simp [entry,a,flip h,changed_pow b,o,Nat.ne_of_gt (Nat.two_pow_pos p)]

theorem looseItem (a : u.used = mark s.used p) (e : item p = true) : entry s u = none := by
  by_cases f : Has s.used p
  · apply noEntry
    rw [a]
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    exact marked.trans ⟨fun h => h.elim id (fun q => q ▸ f),Or.inl⟩
  · have no : ¬obstacle p := by simp [item] at e; unfold obstacle; omega
    have b : tile p ≠ 86 := by simp [item] at e;omega
    simp [entry,a,flip f,changed_pow b,no]

#print axioms sameScore
end Keng.Order
