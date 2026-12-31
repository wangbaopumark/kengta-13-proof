import Journal
import Kings
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

-- Keep the EXACT cleared obstacles in addition to the optimistic region.
structure Node where
  r : Row
  mask : Nat

def origin : Node := ⟨startRow,0⟩
def extend (x : Node) (p : Nat) (r : Row) : Node := ⟨r,mark x.mask p⟩

structure Tracks (s : Player) (x : Node) : Prop where
  fit : Fits s x.r
  barriers : ∀ p, obstacle p → (Has x.mask p ↔ Has s.used p)
  digs : x.r.dug = s.digs
  blasts : x.r.usedB = s.blown
  blank : ¬Has s.used 7 → s.blackBill = 0

-- On a tight continuation, no lower bound on damage can have lost even one HP.
structure Paid (s : Player) (x : Node) : Prop where
  eq : x.r.cost + receipts s = s.spent
  red : s.redBill = 0
  black : Has s.used 7 → s.blackBill = 378

structure Change (s : Player) (x : Node) (u : Player) (y : Node) (a : Option Act) : Prop where
  track : Tracks u y
  back : Paid u y → Paid s x ∧ entry s u = a

variable {s u : Player} {x y : Node} {p : Nat} {r : Row}

theorem track_start : Tracks initial origin := by
  exact ⟨start_fits,fun _ _ => Iff.rfl,rfl,rfl,fun _ => rfl⟩

theorem Tracks.quiet (t : Tracks s x) (f : Fits u x.r)
    (barriers : ∀ p, obstacle p → (Has u.used p ↔ Has s.used p))
    (en : entry s u = none)
    (di : u.digs = s.digs) (bl : u.blown = s.blown)
    (ac : u.spent = s.spent) (rd : u.redBill = s.redBill) (bk : u.blackBill = s.blackBill) :
    Change s x u x none := by
  have b := barriers 7 (by decide +kernel)
  refine ⟨⟨f,fun p h => (t.barriers p h).trans (barriers p h).symm,t.digs.trans di.symm,
    t.blasts.trans bl.symm,fun g => bk.trans (t.blank (mt b.mpr g))⟩,fun a => ⟨⟨?_,?_,?_⟩,en⟩⟩
  · simpa only [receipts,rd,bk,ac] using a.eq
  · exact rd.symm.trans a.red
  · exact fun h => bk.symm.trans (a.black (b.mpr h))

theorem Tracks.itemEvent (t : Tracks s x) (ok : item p = true) (f : Fits u x.r)
    (a : u.used = mark s.used p)
    (di : u.digs = s.digs) (bl : u.blown = s.blown)
    (ac : u.spent = s.spent) (rd : u.redBill = s.redBill) (bk : u.blackBill = s.blackBill) :
    Change s x u x none := by
  apply t.quiet f _ (looseItem a ok) di bl ac rd bk
  intro i hi
  have ne : p ≠ i := by
    rintro rfl
    simp [item] at ok
    unfold obstacle at hi
    omega
  rw [a,marked,or_iff_left ne]

theorem Tracks.more (t : Tracks s x) (a : u.used = mark s.used p) (i : Nat) (h : obstacle i) :
    Has (mark x.mask p) i ↔ Has u.used i := by
  rw [a,marked,marked,t.barriers i h]

-- Ordinary events share the same backward argument:
-- if the new bill is exact then the preceding bill and the event both were exact.
theorem Tracks.gain (t : Tracks s x) (f : Fits u r)
    (o : obstacle p) (freshP : ¬Has s.used p) (a : u.used = mark s.used p)
    (di : r.dug = u.digs) (bl : r.usedB = u.blown)
    (rd : u.redBill = s.redBill) (bk : u.blackBill = s.blackBill)
    {amount fee how : Nat} (sp : u.spent = s.spent + amount)
    (c : r.cost = x.r.cost + fee) (low : fee ≤ amount)
    (kind : (if s.digs < u.digs then 0 else if s.blown < u.blown then 1 else 2) = how) :
    Change s x u (extend x p r) (some (p,how,fee)) := by
  refine ⟨⟨f,t.more a,di,bl,fun g => bk.trans (t.blank (mt (markSub s.used p 7) ?_))⟩,?_⟩
  · rw [a] at g;exact g
  · intro b
    have lower := t.fit.pay
    have exactPaid : r.cost + receipts u = u.spent := b.eq
    have z : receipts u = receipts s := by rw [receipts,rd,bk];rfl
    rw [z] at exactPaid
    refine ⟨⟨by omega,rd.symm.trans b.red,?_⟩,?_⟩
    · intro g
      exact bk.symm.trans (b.black (a.symm ▸ markSub _ _ 7 g))
    · rw [newEntry freshP a o,kind,show u.spent - s.spent = fee by omega]

theorem Tracks.digOne (t : Tracks s x) (f : Fits (dig s p) (wallNext x.r p))
    (o : tile p = 1) (z : ¬Has s.used p) :
    Change s x (dig s p) (extend x p (wallNext x.r p)) (some (p,0,0)) := by
  exact t.gain (amount:=0) f (.inl o) z rfl (congrArg Nat.succ t.digs) t.blasts rfl rfl
    rfl rfl (Nat.le_refl _) (if_pos (Nat.lt_succ_self _))

theorem Tracks.bombOne (t : Tracks s x) (f : Fits (blast s p) (bombNext x.r p))
    (o : 200 ≤ tile p) (z : ¬Has s.used p) :
    Change s x (blast s p) (extend x p (bombNext x.r p)) (some (p,1,0)) := by
  apply t.gain (amount:=0) f (.inr o) z rfl t.digs (congrArg Nat.succ t.blasts) rfl rfl
    rfl rfl (Nat.le_refl _)
  simp [blast,pickup]

theorem Tracks.punch (t : Tracks s x) (edge : edgeLaw s.pos p) (o : 200 ≤ tile p)
    (nb : p ≠ 7) (nr : p ≠ 20) (z : ¬Has s.used p)
    (low : fee x.r p (gems s.used) ≤ hitLoss s (tile p)) :
    Change s x (fight s p) (extend x p (combatNext x.r p (gems s.used)))
      (some (p,2,fee x.r p (gems s.used))) := by
  have f := t.fit
  have vis := f.visible edge (by omega) (by omega) (by omega)
  simp only [fight, if_neg nb, if_neg nr]
  have w := f.regularStep (u:=combatNext x.r p (gems s.used)) (l:=hitLoss s (tile p))
    nr nb vis (leftSub _ _) (rightSub _ _) f.digs f.bombs (angryMono f.hate)
    (Nat.add_le_add_left low _) (Nat.le_refl _) f.axesOK f.bombsOK
  apply t.gain w (.inr o) z rfl t.digs t.blasts rfl rfl rfl rfl low
  simp [changeAt]

#print axioms Tracks.punch
end Keng.Order
