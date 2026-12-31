import Circuit
open Keng
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Keng.Packed

-- Access a finite family through a binary tree of natural-number blocks.
-- High index bits choose a leaf; the low bits pick a 193-bit field there.
inductive Tree where
  | block (v : Nat)
  | fork (l r : Tree)

noncomputable def select (t : Tree) : Nat → Nat :=
  Tree.rec (motive:=fun _ => Nat → Nat)
    (fun value _ => value)
    (fun _ _ l r i => cond (Nat.beq (Nat.mod i 2) 0) (l (Nat.div i 2)) (r (Nat.div i 2)))
    t

noncomputable def readAt (data : Tree) (width i : Nat) : Nat :=
  let block := select data (Nat.div i width)
  Nat.land (Nat.shiftRight block (Nat.mul 193 (Nat.mod i width))) 0x1ffffffffffffffffffffffffffffffffffffffffffffffff


end Keng.Packed
