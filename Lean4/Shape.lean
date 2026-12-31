import Simulation
import Requests
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- Necessary conditions for equality. These use the sharp part of Bound.
structure Optimum (s : Player) : Prop where
  health : life s = 13
  attack : atk s.used = 19
  defense : defn s.used = 15
  shield : gems s.used = 3
  total : income s.used = 1071
  lost : s.spent = 1058
  outside : s.spent - receipts s = 680
  redDamage : s.redBill = 0
  blackDamage : s.blackBill = 378
  tools : s.digs = 4 ∧ s.blown = 5
  empty : axes s.used = 4 ∧ bombs s.used = 5
  subset : s.used ⊑ tightMask
  skipped : ¬Has s.used 103 ∧ ¬Has s.used 153 ∧ ¬Has s.used 167

theorem maskStats :
    atk tightMask = 19 ∧ defn tightMask = 15 ∧ gems tightMask = 3 ∧
    income tightMask = 1071 ∧ axes tightMask = 4 ∧ bombs tightMask = 5 ∧
    ¬Has tightMask 103 ∧ ¬Has tightMask 153 ∧ ¬Has tightMask 167 := by decide +kernel

theorem black_at19 {x : Nat} (h : atk x = 19) :
    black x = 12*(49-defn x)-10*gems x := by
  rw [black,h]
  simp [price,bill,mirror,regular,foe]

theorem Fits.tight {s : Player} {r : Row} {P : Row → Prop}
    (f : Fits s r) (env : Envelope P) (hr : P r)
    (atEnd : s.pos = 6) (thresh : 13 ≤ life s) : Tight r := by
  have b := f.blackOn (.inr atEnd)
  have g := f.passed b
  have ha := f.armed g
  apply (env.kings r hr (Nat.le_trans ha (atkMono f.seen))).2
  have redLoss := Nat.le_trans (redDown f.seen ha) (f.rp g)
  have blackLoss := Nat.le_trans (blackDown f.seen ha) (f.bp b)
  have atMost := f.pay
  have rev := payMono f.seen
  unfold receipts at atMost
  unfold life at thresh
  omega

theorem Fits.details {s : Player} {r : Row} {P : Row → Prop}
    (f : Fits s r) (env : Envelope P) (hr : P r)
    (atEnd : s.pos = 6) (thresh : 13 ≤ life s) : Optimum s := by
  obtain ⟨area,l,n,u⟩ := f.tight env hr atEnd thresh
  have b := f.blackOn (.inr atEnd)
  have g := f.passed b
  have seen := f.seen
  rw [area] at seen
  obtain ⟨a,d,q,y,m,z,no103,no153,no167⟩ := maskStats
  have ha := Nat.le_antisymm (Nat.le_trans (atkMono seen) (Nat.le_of_eq a)) (f.armed g)
  have hd := Nat.le_trans (defMono seen) (Nat.le_of_eq d)
  have hq := Nat.le_trans (gemMono seen) (Nat.le_of_eq q)
  have hi := Nat.le_trans (payMono seen) (Nat.le_of_eq y)
  have bk := f.bp b
  rw [black_at19 ha] at bk
  have account := f.pay
  rw [l,receipts] at account
  have av := Nat.le_trans (axeMono seen) (Nat.le_of_eq m)
  have bv := Nat.le_trans (bombMono seen) (Nat.le_of_eq z)
  have tool1 := f.digs
  have tool2 := f.bombs
  rw [n] at tool1
  rw [u] at tool2
  have ok1 := f.axesOK
  have ok2 := f.bombsOK
  have hp := Nat.le_antisymm (f.finish env hr atEnd) thresh
  refine ⟨hp,ha,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,seen,⟨mt (seen _) no103,mt (seen _) no153,
    mt (seen _) no167⟩⟩ <;> unfold life at hp <;> (try unfold receipts) <;> omega

theorem every_winner {P : Row → Prop} (env : Envelope P) {ks : List Nat} {s : Player}
    (h : play initial ks = some s) (atEnd : s.pos = 6) (thresh : 13 ≤ life s) :
    Optimum s := by
  obtain ⟨r,hr,f⟩ := play_safe env (start_fits.enter env.initial) h
  exact f.details env hr atEnd thresh

#print axioms every_winner
end Keng
