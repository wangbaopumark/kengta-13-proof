import Combat
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- Inventory is computed from the set of distinct consumed tiles.
-- spent is cumulative actual damage, including the two kings.
structure Player where
  pos : Nat := 162
  face : Nat := 0
  used : Nat := 0
  digs : Nat := 0
  blown : Nat := 0
  hate : Nat := 0
  spent : Nat := 0
  -- Separate receipts record what the two fights actually charged.
  redBill : Nat := 0
  blackBill : Nat := 0
  deriving Repr

def initial : Player := {}
def life (s : Player) := income s.used - s.spent
def withFace (s : Player) (d : Nat) := {s with face := d}
def moveTo (s : Player) (p : Nat) := {s with pos := p}
def pickup (s : Player) (p : Nat) := {s with used := mark s.used p}
def dig (s : Player) (p : Nat) := {pickup s p with digs := s.digs+1}
def blast (s : Player) (p : Nat) := {pickup s p with blown := s.blown+1}
def hitLoss (s : Player) (t : Nat) :=
  damage t (atk s.used) (defn s.used) (gems s.used) s.hate
def fight (s : Player) (p : Nat) :=
  let cost := hitLoss s (tile p)
  let u := {pickup s p with hate := angry (tile p) s.hate, spent := s.spent + cost}
  if p = 20 then {u with redBill := s.redBill+cost}
  else if p = 7 then {u with blackBill := s.blackBill+cost}
  else u

def item (p : Nat) : Bool := 1 < tile p && tile p < 86
def fresh (s : Player) (p : Nat) : Bool := !s.used.testBit p
def canTake (s : Player) (p : Nat) : Bool := fresh s p && item p
def takeDir (s : Player) : List Nat → Nat
  | [] => 4
  | d::ds => if canTake s (nextCell s.pos d) then d else takeDir s ds

inductive Op where | walk | gentle | pick | bomb

-- An ordinary fight, dig or blast consumes the target and leaves the hero
-- where he stood. A walk onto an item also changes position.
def contact (s : Player) (p : Nat) (op : Op) : Option Player :=
  match op with
  | .gentle => if canTake s p then some (pickup s p) else none
  | .pick =>
    if fresh s p && tile p == 1 && s.digs < axes s.used then some (dig s p) else none
  | .bomb =>
    if fresh s p && 200 ≤ tile p && tile p != 229 && tile p != 245 &&
        s.blown < bombs s.used then some (blast s p) else none
  | .walk =>
    if p = 6 then
      -- MT0: HP -= 12; require survival; HP += 12; win.
      if 12 < life s then some (moveTo s p) else none
    else if tile p = 86 then none
    else if tile p = 0 ∨ Has s.used p then some (moveTo s p)
    else if item p then some (moveTo (pickup s p) p)
    else if 200 ≤ tile p ∧ canHit (tile p) (atk s.used) (defn s.used) = true ∧
            hitLoss s (tile p) < life s then some (fight s p)
    else none

def interact (s : Player) (d : Nat) (op : Op) : Option Player :=
  let p := nextCell s.pos d
  if d < 4 ∧ p < 169 then contact s p op else none

-- 0..3 up/right/down/left. 4..7 turn to that direction.
-- 8 gentle pickup with engine priority. 9 pickaxe. 10 bomb.
def step (s : Player) (k : Nat) : Option Player :=
  if s.pos = 6 then none
  else if k < 4 then interact (withFace s k) k .walk
  else if k < 8 then some (withFace s (k-4))
  else if k = 8 then interact s (takeDir s [s.face,0,2,3,1]) .gentle
  else if k = 9 then interact s s.face .pick
  else if k = 10 then interact s s.face .bomb
  else none

def play (s : Player) : List Nat → Option Player
  | [] => some s
  | k::ks => (step s k).bind (fun u => play u ks)
def score (ks : List Nat) : Option Nat := do
  let s ← play initial ks
  if s.pos = 6 then some (life s) else none

end Keng
