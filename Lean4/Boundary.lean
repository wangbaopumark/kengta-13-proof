import Advance
import Refund
import Shape
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

-- A sharper version of the boundary: 137 has not been cleared yet.
def required : List Nat := [123,14,106,85,58,74,49,24,81,79,52,34,134]
def Boundary (s : Player) : Prop :=
  s.digs = 4 ∧ s.blown = 3 ∧ s.spent - receipts s = 506 ∧
  ∃ extra, (extra=70 ∨ extra=84) ∧
    ∀ p, obstacle p → (Has s.used p ↔ p ∈ extra :: required)

def Passes (s : Player) (ks : List Nat) (u : Player) : Prop :=
  ∃ front k tail a b, ks = front ++ k :: tail ∧
    play s front = some a ∧ step a k = some b ∧ entry a b = some (106,0,0) ∧
    Boundary b ∧ play b tail = some u

def m70 : Nat := 0x4008000400002284400412000401004000
def m84 : Nat := 0x4008000400003284000412000401004000
def boundaryTest (x : Node) : Bool :=
  x.r.dug == 4 && x.r.usedB == 3 && x.r.cost == 506 && (x.mask == m70 || x.mask == m84)

variable {s u v : Player} {x : Node} {ks : List Nat} {k : Nat} {P : Row → Prop}

theorem boundaryMasks : ((List.range 169).all fun p =>
    decide ((Has m70 p ↔ p ∈ 70::required) ∧ (Has m84 p ↔ p ∈ 84::required))) = true := by
  decide +kernel

theorem hitBoundary (t : Tracks s x) (b : Paid s x) (ok : boundaryTest x = true) :
    Boundary s := by
  simp only [boundaryTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨n,a⟩,c⟩,m⟩ := ok
  have e := b.eq
  refine ⟨t.digs.symm.trans n,t.blasts.symm.trans a,by omega,?_⟩
  have mask (p : Nat) (h : obstacle p) := of_decide_eq_true (List.all_eq_true.mp boundaryMasks p
    (List.mem_range.mpr (onBoard (by unfold obstacle at h; omega))))
  rcases m with m|m
  · refine ⟨70,.inl rfl,fun p h => ?_⟩
    rw [←t.barriers p h,m];exact (mask p h).1
  · refine ⟨84,.inr rfl,fun p h => ?_⟩
    rw [←t.barriers p h,m];exact (mask p h).2

theorem Passes.push (a : step s k = some u) (h : Passes u ks v) : Passes s (k::ks) v := by
  obtain ⟨front,j,tail,r,w,rfl,one,two,act,bd,left⟩ := h
  refine ⟨k::front,j,tail,r,w,rfl,?_,two,act,bd,left⟩
  rw [play,a];exact one

-- Dropping a branch only needs ONE point of strict slack certified
-- against an already-closed row. Refund this point and replay its suffix.
def Cheaper (P : Row → Prop) (x : Node) :=
  ∃ r, P r ∧ Covers r x.r ∧ r.cost < x.r.cost

theorem noSlack (env : Envelope P) (t : Tracks s x) (bad : Cheaper P x)
    (h : play s ks = some u) (win : u.pos=6) (o : Optimum u) : False := by
  obtain ⟨r,pr,c,lt⟩ := bad
  have paid := t.fit.pay
  have f := t.fit.cover c
  have g : Fits (refund s 1) r :=
    ⟨f.pos,f.iron,f.spot,f.seen,f.trail,f.redOn,f.blackOn,f.passed,f.armed,
     by change r.cost + receipts s ≤ s.spent-1;omega,
     f.digs,f.bombs,f.hate,f.green,f.rp,f.bp,f.axesOK,f.bombsOK⟩
  obtain ⟨_,k⟩ := refund_play (show 1 ≤ s.spent by omega) h
  obtain ⟨y,py,ey⟩ := play_safe env ⟨_,pr,g⟩ k
  have w := ey.finish env py win
  change income u.used - (u.spent - 1) ≤ 13 at w
  have i := o.total
  have p := o.lost
  omega

#print axioms noSlack
end Keng.Order
