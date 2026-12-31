import Terrain
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- A row is an upper estimate of accessible tiles and lower estimates of
-- non-royal damage, tools used, hatred and already acquired green gems.
structure Row where
  area : Nat
  cost : Nat := 0
  dug : Nat := 0
  usedB : Nat := 0
  hate : Nat := 0
  minQ : Nat := 0
  deriving Repr, Inhabited

def startRow : Row := {area := sight 162}
def grow (r : Row) (p : Nat) : Row := {r with area := r.area ||| sight p}
def wallNext (r : Row) (p : Nat) : Row := {grow r p with dug := r.dug+1}
def bombNext (r : Row) (p : Nat) : Row := {grow r p with usedB := r.usedB+1}
def fee (r : Row) (p j : Nat) := price (tile p) (atk r.area) (defn r.area) j r.hate
def combatNext (r : Row) (p j : Nat) : Row :=
  {grow r p with cost := r.cost + fee r p j, hate := angry (tile p) r.hate, minQ := j}
def red (x : Nat) := price 245 (atk x) (defn x) (gems x) 0
def black (x : Nat) := price 229 (atk x) (defn x) (gems x) 0
def receipts (s : Player) := s.redBill + s.blackBill

-- The sole tight region in the strengthened table. This is a candidate
-- conclusion, checked at the end of EVERY represented row of attack ≥ 19.
def tightMask : Nat := 0x7bbdfe934c3f777f7bffbefefbb7fbff47d7f67e97
def Tight (r : Row) : Prop :=
  r.area = tightMask ∧ r.cost = 680 ∧ r.dug = 4 ∧ r.usedB = 5
def Bound (r : Row) : Prop :=
  income r.area ≤ r.cost + red r.area + black r.area + 13 ∧
  (r.cost + red r.area + black r.area + 13 ≤ income r.area → Tight r)

structure Covers (u r : Row) : Prop where
  area : r.area ⊑ u.area
  cost : u.cost ≤ r.cost
  dug : u.dug ≤ r.dug
  usedB : u.usedB ≤ r.usedB
  hate : u.hate ≤ r.hate
  minQ : u.minQ ≤ r.minQ

def Protected (P : Row → Prop) (r : Row) := ∃ u, P u ∧ Covers u r

-- A post-fixed family of regions. It need not describe possible play exactly.
-- Its clauses refer only to one local decision at a time.
structure Envelope (P : Row → Prop) : Prop where
  initial : Protected P startRow
  kings : ∀ r, P r → 19 ≤ atk r.area → Bound r
  redGate : ∀ r, P r → Has r.area 20 → 19 ≤ atk r.area → Protected P (grow r 20)
  pick : ∀ r, P r → ∀ p, p ∈ cells 1 → Has r.area p →
    r.dug < axes r.area → Protected P (wallNext r p)
  bomb : ∀ r, P r → ∀ p, p ∈ foes → Has r.area p →
    r.usedB < bombs r.area → Protected P (bombNext r p)
  battle : ∀ r, P r → ∀ p, p ∈ foes → Has r.area p → canTry (tile p) (atk r.area) = true →
    ∀ j, r.minQ ≤ j → j ≤ gems r.area → r.cost + fee r p j < income r.area →
    Protected P (combatNext r p j)

-- The kings may already have been defeated. Their actual costs are set
-- aside in the invariant, even if the player later backtracks for items.
structure Fits (s : Player) (r : Row) : Prop where
  pos : s.pos < 169
  iron : tile s.pos ≠ 86
  spot : sight s.pos ⊑ r.area
  seen : s.used ⊑ r.area
  trail : ∀ i, Has s.used i → sight i ⊑ r.area
  redOn : s.pos = 20 → Has s.used 20
  blackOn : s.pos = 7 ∨ s.pos = 6 → Has s.used 7
  passed : Has s.used 7 → Has s.used 20
  armed : Has s.used 20 → 19 ≤ atk s.used
  pay : r.cost + receipts s ≤ s.spent
  digs : r.dug ≤ s.digs
  bombs : r.usedB ≤ s.blown
  hate : r.hate ≤ s.hate
  green : r.minQ ≤ gems s.used
  rp : Has s.used 20 → red s.used ≤ s.redBill
  bp : Has s.used 7 → black s.used ≤ s.blackBill
  axesOK : s.digs ≤ axes s.used
  bombsOK : s.blown ≤ Keng.bombs s.used

def Within (P : Row → Prop) (s : Player) := ∃ r, P r ∧ Fits s r

variable {s : Player} {r u : Row} {P : Row → Prop}

theorem Fits.cover (f : Fits s r) (c : Covers u r) : Fits s u :=
  { f with
    spot := via f.spot c.area
    seen := via f.seen c.area
    trail := fun i h => via (f.trail i h) c.area
    pay := Nat.le_trans (Nat.add_le_add_right c.cost _) f.pay
    digs := Nat.le_trans c.dug f.digs
    bombs := Nat.le_trans c.usedB f.bombs
    hate := Nat.le_trans c.hate f.hate
    green := Nat.le_trans c.minQ f.green }

theorem Fits.enter (f : Fits s r) (c : Protected P r) : Within P s := by
  obtain ⟨v,hv,d⟩ := c
  exact ⟨v,hv,f.cover d⟩

theorem start_fits : Fits initial startRow := by
  refine ⟨by decide, ?_, subSelf _, zeroSub _, ?_, ?_, ?_, ?_, ?_, ?_,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _,?_,?_,Nat.zero_le _,Nat.zero_le _⟩
  · change tile 162 ≠ 86; rw [startTile]; decide
  · intro i h; simp [initial, Has] at h
  · simp [initial]
  · simp [initial]
  · simp [initial, Has]
  · simp [initial, Has]
  · exact Nat.le_refl _
  · simp [initial,Has]
  · simp [initial,Has]

theorem redDown {x y : Nat} (le : x ⊑ y) (h : 19 ≤ atk x) : red y ≤ red x :=
  royal_bound (t:=245) (by decide) (by decide) h le

theorem blackDown {x y : Nat} (le : x ⊑ y) (h : 19 ≤ atk x) : black y ≤ black x :=
  royal_bound (t:=229) (by decide) (by decide) (by change 11 < atk x; omega) le

theorem Fits.finish (f : Fits s r) (a : Envelope P) (pr : P r) (e : s.pos = 6) :
    life s ≤ 13 := by
  have b := f.blackOn (.inr e)
  have g := f.passed b
  have h := f.armed g
  have h' := (a.kings _ pr (Nat.le_trans h (atkMono f.seen))).1
  have x := redDown f.seen h
  have y := blackDown f.seen h
  have z := payMono f.seen
  have w := f.pay
  unfold receipts at w
  have c := f.rp g
  have d := f.bp b
  unfold life
  omega

end Keng
