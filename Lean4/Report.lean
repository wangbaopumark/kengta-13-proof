import Examples
open Keng

-- CSV for the companion diagram. Not a dependency of the proofs.
def report (id : Nat) (ks : List Nat) (target : Order.Word) : IO Unit := do
  if Order.outcome ks != some (13,target) then
    throw (IO.userError "journal does not match the listed order")
  let mut s := initial
  for (k,i) in ks.zipIdx do
    let some u := step s k | throw (IO.userError "invalid key")
    if let some (p,m,l) := Order.entry s u then
      let row := [id,ks.length,i+1,p,m,l,s.pos,life s,life u,atk s.used,defn s.used,
        10*gems s.used,s.hate,axes u.used - u.digs,bombs u.used - u.blown,u.spent,u.used]
      IO.println (String.intercalate "," (row.map toString))
    s := u

def main : IO Unit := do
  IO.println (String.intercalate "," (tiles.toList.map toString))
  for ((ks,target),i) in (Order.examples.zip Order.orders).zipIdx do
    report (i+1) ks target
