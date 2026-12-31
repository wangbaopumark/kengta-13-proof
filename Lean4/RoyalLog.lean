import Progress
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

variable {s : Player} {x : Node}

theorem Tracks.redStep (t : Tracks s x) (e : edgeLaw s.pos 20)
    (z : ¬Has s.used 20) (ok : canHit (tile 20) (atk s.used) (defn s.used) = true) :
    Change s x (fight s 20) (extend x 20 (grow x.r 20)) (some (20,2,0)) := by
  have a : (fight s 20).used = mark s.used 20 := rfl
  refine ⟨⟨t.fit.openRed e z ok,t.more a,t.digs,t.blasts,
    fun g => t.blank (mt (markSub s.used 20 7) g)⟩,?_⟩
  intro b
  have hz : s.redBill + hitLoss s (tile 20) = 0 := b.red
  have hc : x.r.cost + (s.redBill + hitLoss s (tile 20) + s.blackBill) =
      s.spent + hitLoss s (tile 20) := b.eq
  refine ⟨⟨by unfold receipts; omega,by omega,?_⟩,?_⟩
  · exact fun g => False.elim (z (t.fit.passed g))
  · rw [newEntry z a (by decide +kernel)]
    have free : hitLoss s (tile 20) = 0 := by omega
    simp [fight,pickup,free]

theorem Tracks.blackStep (t : Tracks s x) (e : edgeLaw s.pos 7)
    (z : ¬Has s.used 7) :
    Change s x (fight s 7) (extend x 7 x.r) (some (7,2,378)) := by
  have a : (fight s 7).used = mark s.used 7 := rfl
  refine ⟨⟨t.fit.throughBlack e z,t.more a,t.digs,t.blasts,
    fun g => False.elim (g (marked.mpr (.inr rfl)))⟩,?_⟩
  intro b
  have h := t.blank z
  have hz : s.blackBill + hitLoss s (tile 7) = 378 := b.black (marked.mpr (.inr rfl))
  have hc : x.r.cost + (s.redBill + (s.blackBill + hitLoss s (tile 7))) =
      s.spent + hitLoss s (tile 7) := b.eq
  refine ⟨⟨by unfold receipts; omega,b.red,fun g => False.elim (z g)⟩,?_⟩
  rw [newEntry z a (by decide +kernel)]
  have due : hitLoss s (tile 7) = 378 := by omega
  simp [fight,pickup,due];omega

#print axioms Tracks.blackStep
end Keng.Order
