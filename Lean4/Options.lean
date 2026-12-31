import RoyalLog
import Static
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

-- All proposed non-silent successors. A green gem count j corresponds to
-- the actual number already picked up at combat time, not the maximum.
structure Hop where
  act : Act
  dest : Node

def existsAt (x : Node) (p : Nat) : Bool :=
  x.r.area.testBit p && !x.mask.testBit p

def walls (x : Node) (v : Totals) : List Hop :=
  if x.r.dug < v.n then Packed.rocks.flatMap fun w =>
    if existsAt x w.cell then
      [⟨(w.cell,0,0),extend x w.cell {x.r with area:=x.r.area ||| w.view,dug:=x.r.dug+1}⟩]
    else []
  else []

def actions (x : Node) (v : Totals) (w : Packed.Site) : List Hop :=
  if existsAt x w.cell then
    let more := {x.r with area:=x.r.area ||| w.view}
    (if x.r.usedB < v.b then
      [⟨(w.cell,1,0),extend x w.cell {more with usedB:=x.r.usedB+1}⟩] else []) ++
    (if canTry w.value v.a then
      (List.range (v.q+1)).flatMap fun j =>
        let c := price w.value v.a v.d j x.r.hate
        if x.r.minQ ≤ j ∧ x.r.cost+c < v.hp then
          [⟨(w.cell,2,c),extend x w.cell
            {more with cost:=x.r.cost+c, hate:=angry w.value x.r.hate, minQ:=j}⟩]
        else []
    else [])
  else []

def hops (x : Node) (v : Totals) : List Hop :=
  (if existsAt x 20 && 19 ≤ v.a then
    [⟨(20,2,0),extend x 20 (grow x.r 20)⟩] else []) ++
  (if x.mask.testBit 20 && !x.mask.testBit 7 then
    [⟨(7,2,378),extend x 7 x.r⟩] else []) ++
  walls x v ++ Packed.beasts.flatMap (actions x v)

abbrev options (x : Node) := hops x (totals x.r.area)
variable {x : Node} {p j : Nat}

theorem wallHop (w : p ∈ cells 1) (vis : existsAt x p = true) (a : x.r.dug < axes x.r.area) :
    (⟨(p,0,0),extend x p (wallNext x.r p)⟩ : Hop) ∈ options x := by
  apply List.mem_append_left
  apply List.mem_append_right
  unfold walls
  rw [if_pos (show x.r.dug < (totals x.r.area).n from a),Packed.rock_table]
  refine List.mem_flatMap.mpr ⟨Packed.describe p,List.mem_map.mpr ⟨p,w,rfl⟩,?_⟩
  dsimp only [Packed.describe]
  rw [if_pos vis]
  exact List.mem_singleton_self _

theorem foeHop {e : Hop} (g : p ∈ foes)
    (z : e ∈ actions x (totals x.r.area) (Packed.describe p)) : e ∈ options x := by
  apply List.mem_append_right
  rw [Packed.mob_table]
  exact List.mem_flatMap.mpr ⟨Packed.describe p,List.mem_map.mpr ⟨p,g,rfl⟩,z⟩

theorem bombHop (g : p ∈ foes) (vis : existsAt x p = true) (a : x.r.usedB < bombs x.r.area) :
    (⟨(p,1,0),extend x p (bombNext x.r p)⟩ : Hop) ∈ options x := by
  apply foeHop g
  unfold actions
  dsimp only [Packed.describe]
  rw [if_pos vis]
  apply List.mem_append_left
  rw [if_pos (show x.r.usedB < (totals x.r.area).b from a)]
  exact List.mem_singleton_self _

theorem fightHop (g : p ∈ foes) (vis : existsAt x p = true)
    (hit : canTry (tile p) (atk x.r.area) = true) (lo : x.r.minQ ≤ j) (hi : j ≤ gems x.r.area)
    (surv : x.r.cost + fee x.r p j < income x.r.area) :
    (⟨(p,2,fee x.r p j),extend x p (combatNext x.r p j)⟩ : Hop) ∈ options x := by
  apply foeHop g
  unfold actions
  dsimp only [Packed.describe]
  rw [if_pos vis]
  apply List.mem_append_right
  rw [if_pos (show canTry (tile p) (totals x.r.area).a = true from hit)]
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
  dsimp only
  split
  · exact List.mem_singleton_self _
  · rename_i neg
    exact False.elim (neg ⟨lo,surv⟩)

theorem redHop (vis : existsAt x 20 = true) (atk19 : 19 ≤ atk x.r.area) :
    (⟨(20,2,0),extend x 20 (grow x.r 20)⟩ : Hop) ∈ options x := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp [vis,show 19 ≤ (totals x.r.area).a from atk19]

theorem blackHop (op : Has x.mask 20) (cl : ¬Has x.mask 7) :
    (⟨(7,2,378),extend x 7 x.r⟩ : Hop) ∈ options x := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  unfold Has at *
  simp [op,cl]

end Keng.Order
