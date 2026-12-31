import Lean
import Packing
import Decode
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Keng.Packed

-- Untrusted elaborator. Its only product is a closed tree of Nat literals.
-- Correctness concerns an arbitrary table, not the file format or its parser.
def codeAt (data : ByteArray) (p : Nat) : Nat :=
  number data p 29 + ((address data (p+29)) <<< 169)

def makeTree (data : ByteArray) (n base stride width : Nat) : Nat → Expr
  | 0 =>
    let v := (List.range width).foldr
      (fun i acc => (acc <<< 193) + codeAt data ((base*width+i)*38)) 0
    mkApp (mkConst ``Tree.block) (mkRawNatLit v)
  | h+1 =>
    if base ≥ n then mkApp (mkConst ``Tree.block) (mkRawNatLit 0)
    else mkApp2 (mkConst ``Tree.fork) (makeTree data n base (stride*2) width h)
      (makeTree data n (base+stride) (stride*2) width h)

elab "readRows " path:str " width " b:num : term => do
  let data ← IO.FS.readBinFile path.getString
  let width := b.getNat
  let n := (data.size/38 + width-1)/width
  return makeTree data n 0 1 width (n.log2+1)

end Keng.Packed
