import Catalog
import CheckOrder
import KernelData
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Keng.Order

-- Each node occupies two consecutive 193-bit entries. The second holds
-- the exact barrier set and an index into the proposed suffix lists.
noncomputable def pairs : Packed.Tree := readRows "Data/order.dat" width 128
noncomputable def cards : Index := fun i =>
  let a := Packed.readAt pairs 128 (Nat.mul i 2)
  let b := Packed.readAt pairs 128 (Nat.succ (Nat.mul i 2))
  ⟨⟨Packed.unpack a, Nat.land b 0x1ffffffffffffffffffffffffffffffffffffffffff⟩,
   catalog (Nat.shiftRight b 169)⟩

def first : Card := ⟨origin,orders⟩
theorem card_zero : inIndex cards 6710 first := by
  refine ⟨0,by decide,?_⟩
  have eq : (cards 0).x = origin := sameNode_ok (by decide +kernel)
  have tails : (cards 0).suffixes = orders := by decide +kernel
  change Card.mk (cards 0).x (cards 0).suffixes = Card.mk origin orders
  rw [eq,tails]

abbrev Section := Checked (Packed.pool Packed.data) 332133 cards 6710
#print axioms card_zero
end Keng.Order
