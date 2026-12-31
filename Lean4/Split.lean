import Refund
import Shortcuts
import Geometry
import Checkpoint
import Shape
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

namespace Checkpoint
-- This condition includes both cuts of the handwritten proof. We only
-- require the eight landmarks, four digs, three bombs and this superset
-- of permitted obstacles. Items and the order of operations are free.
def permits : List Nat := [123,14,106,70,84,85,58,74,49,24,81,79,52,34,134,137]
structure Mid (s : Player) : Prop where
  reach : Reached s
  tools : s.digs=4 ∧ s.blown=3
  only : ∀ p, Has s.used p → (tile p=1 ∨ 200 ≤ tile p) → p ∈ permits

-- Grants all 61 wall positions at once. All picks have been used.
def middle : Row := {area := 0xb0dfe93483f577f7bfdbedefab73bff47d7f67e97,
                     cost := 506,dug := 4,usedB := 3}

theorem middleMap :
    inside (sight 162) middle.area = true ∧
    (permits.all fun i => inside (sight i) middle.area) = true ∧
    income middle.area = 821 ∧ atk middle.area = 17 ∧ defn middle.area = 13 ∧
    gems middle.area = 2 ∧ axes middle.area = 4 ∧ bombs middle.area = 3 := by
  decide +kernel

def ordinary (s : Player) := s.spent - receipts s

variable {P : Row → Prop} {s u : Player} {ks tail : List Nat}
theorem mid_scope (h : play initial ks = some s) (m : Mid s) : Area middle.area s := by
  apply restricted_area h (inside_ok.mp middleMap.1)
  intro p hp wall
  exact inside_ok.mp (List.all_eq_true.mp middleMap.2.1 p (m.only p hp wall))

theorem mid_fits (env : Envelope P) (h : play initial ks = some s) (m : Mid s) :
    Fits (refund s (ordinary s - 506)) middle := by
  have zone := mid_scope h m
  have low := before env h m.reach
  obtain ⟨r,_,f⟩ := play_safe env (start_fits.enter env.initial) h
  refine ⟨zone.pos,zone.iron,zone.spot,zone.seen,zone.trail,f.redOn,f.blackOn,f.passed,
    f.armed,?_,Nat.le_of_eq m.tools.1.symm,Nat.le_of_eq m.tools.2.symm,
    Nat.zero_le _,Nat.zero_le _,f.rp,f.bp,f.axesOK,f.bombsOK⟩
  change 506 + receipts s ≤ s.spent - (s.spent - receipts s - 506)
  omega

-- If a successful prefix paid even one point more than 506, refunding
-- the excess and leaving everything else unchanged would breach the
-- bound starting at the certified middle row.
theorem exact_front (env : Envelope P) (mid : P middle)
    (h : play initial ks = some s) (m : Mid s)
    (k : play s tail = some u) (win : u.pos=6) (hp : 13 ≤ life u) :
    ordinary s = 506 := by
  let delta := ordinary s - 506
  have hd : delta ≤ s.spent := by unfold delta ordinary; omega
  obtain ⟨_,run⟩ := refund_play hd k
  obtain ⟨r,pr,f⟩ := play_safe env ⟨middle,mid,mid_fits env h m⟩ run
  have cap := f.finish env pr win
  change income u.used - (u.spent - delta) ≤ 13 at cap
  have low : 506 ≤ ordinary s := before env h m.reach
  have enough : delta ≤ u.spent := (refund_play hd k).1
  unfold life at hp
  unfold delta at cap enough
  omega

theorem split_bill (env : Envelope P) (mid : P middle)
    (h : play initial ks = some s) (m : Mid s)
    (k : play s tail = some u) (win : u.pos=6) (hp : 13 ≤ life u) :
    ordinary s = 506 ∧ ordinary u - ordinary s = 174 ∧
    u.redBill = 0 ∧ u.blackBill = 378 ∧ income u.used = 1071 ∧ life u = 13 := by
  have a := exact_front env mid h m k win hp
  have o := every_winner env (concat_play h k) win hp
  refine ⟨a,?_,o.redDamage,o.blackDamage,o.total,o.health⟩
  rw [a, ordinary, o.outside]

#print axioms split_bill
end Checkpoint

end Keng
