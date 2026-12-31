import Witness
import Examples
open Keng

def showPlayer (s : Player) : String :=
  let c := s.used
  s!"{s.pos},{life s},{atk c},{defn c},{10 * gems c},{s.hate},{axes c - s.digs},{bombs c - s.blown}"

def traceLine (id : String) (ks : List Nat) : IO Unit := do
  let mut s := initial
  IO.println s!"{id},0,{showPlayer s}"
  let mut i := 0
  for k in ks do
    i := i+1
    let some u := step s k | throw (IO.userError s!"route {id} fails at command {i}")
    s := u
    IO.println s!"{id},{i},{showPlayer s}"

def main (args : List String) : IO Unit := do
  traceLine "A" routeA
  traceLine "B" routeB
  if args.contains "examples" then
    for (ks,i) in Order.examples.zipIdx do
      traceLine (toString (i+1)) ks
