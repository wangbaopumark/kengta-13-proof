import Boundary
import Pattern
import Witness
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Keng.Order

-- At the fourth dig both recorded runs stand at (2,9). Temporary HP is
-- 240, even though the optimistic middle region would grant 315.
def atDig (used : Nat) : Player :=
  {pos:=119,face:=0,used:=used,digs:=4,blown:=3,hate:=7,spent:=506}
def cutA := atDig 1248950632115525063436536300888649883860360195
def cutB := atDig 1248950632115525063455877933410863233244355587
deriving instance DecidableEq for Player

def checkCut (s : Player) (p : Nat) : Bool :=
  s.digs == 4 && s.blown == 3 && s.spent - receipts s == 506 &&
  ((List.range 169).all fun i => decide (obstacle i → (Has s.used i ↔ i ∈ p::required)))

theorem cut_ok {s : Player} {p : Nat} (q : p=70 ∨ p=84) (h : checkCut s p = true) :
    Boundary s := by
  simp only [checkCut,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  refine ⟨a,b,c,p,q,fun i o => ?_⟩
  have m := onBoard (p:=i) (by unfold obstacle at o; omega)
  exact of_decide_eq_true (List.all_eq_true.mp d i (List.mem_range.mpr m)) o

theorem examples_at_cut :
    play initial (routeA.take 232) = some cutA ∧ Boundary cutA ∧ life cutA = 240 ∧
    play initial (routeB.take 208) = some cutB ∧ Boundary cutB ∧ life cutB = 240 := by
  exact ⟨by decide +kernel,cut_ok (.inl rfl) (by decide +kernel),by decide +kernel,
         by decide +kernel,cut_ok (.inr rfl) (by decide +kernel),by decide +kernel⟩

theorem recordings_in_list :
    outcome routeA = some (13,orders[5]) ∧ outcome routeB = some (13,orders[1]) := by
  decide +kernel

#print axioms examples_at_cut
#print axioms recordings_in_list
end Keng.Order
