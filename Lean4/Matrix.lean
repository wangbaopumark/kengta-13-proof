import Game
open Keng

-- External model audit only. The proof does not import this file.
def main : IO Unit := do
  IO.println (String.intercalate "," ((List.range 169).map fun p => toString (tile p)))
  for t in [202,203,205,209,210,211,217,221,226,229,245] do
    let mut out : Array String := #[toString t]
    for a in [10:21] do
      for d in [10:17] do
        for j in [0:4] do
          for h in [0:53] do
            out := out.push (if canHit t a d then toString (damage t a d j h) else "-1")
    IO.println (String.intercalate "," out.toList)
