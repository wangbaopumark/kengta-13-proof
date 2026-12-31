import OrderData
import Witness
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Keng.Tests
open Keng.Packed

-- Small negative controls. Deliberately modify independent obligations.
-- These theorems are tested, not imported by Final.
def rHint : Nat := 0x510c3510c14fd3e4dfbc4dc3d4d4514d7e44d4510310d00002
def gHint : Nat := 0x511705116f5116e5116d5116c5116b5116a51169511685116751166
noncomputable def cheaperTop : Row := {pool data 0 with cost:=750}
noncomputable def erased : Order.Index := fun i =>
  if i=0 then {Order.cards 0 with suffixes:=Order.orders.drop 1} else Order.cards i

theorem wrong_price :
    Priced (pool data 0) (sumFast (pool data 0).area) = true ∧
    Priced cheaperTop (sumFast cheaperTop.area) = false := by decide +kernel

theorem wrong_reference :
    check data 332133 1 rHint = true ∧
    check data 332133 1 (rHint ||| 1048575) = false := by decide +kernel

theorem missing_order :
    Order.verify (pool data) 332133 Order.cards 6710 0 gHint = true ∧
    Order.verify (pool data) 332133 erased 6710 0 gHint = false := by decide +kernel

theorem invalid_inputs :
    score (11 :: routeA) = none ∧ score (routeB ++ [0]) = none ∧
    score (routeA.take 362) = none := by decide +kernel

#print axioms wrong_price
#print axioms wrong_reference
#print axioms missing_order
#print axioms invalid_inputs
end Keng.Tests
