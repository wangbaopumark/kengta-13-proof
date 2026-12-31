import Journal
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

-- Seven placements of the extra wall. 70 opens only after 58.
def digAt (p : Nat) : Act := (p,0,0)
def bombAt (p : Nat) : Act := (p,1,0)
def hit (p cost : Nat) : Act := (p,2,cost)

def opening : List Word :=
  let a := hit 58 124
  let b := hit 74 98
  let c := hit 49 60
  [[a,b,c,digAt 84],[a,b,c,digAt 70],
   [a,b,digAt 84,c],[a,b,digAt 70,c],
   [a,digAt 84,b,c],[a,digAt 70,b,c],[digAt 84,a,b,c]]

def eitherWay (a b : Act) : List Word := [[a,b],[b,a]]

def orders : List Word :=
  opening.flatMap fun part =>
    (eitherWay (hit 134 0) (digAt 14)).flatMap fun center =>
      (eitherWay (hit 157 0) (hit 137 0)).map fun pair =>
        [digAt 123,bombAt 85] ++ part ++
        [bombAt 24,bombAt 81,hit 79 12,hit 52 107,hit 34 105] ++ center ++
        [digAt 106, hit 131 76,bombAt 76] ++ pair ++
        [hit 151 98,bombAt 53,hit 20 0,hit 7 378]

theorem count_orders : orders.length = 28 ∧ orders.Nodup ∧
    (orders.all fun w => w.length == 22) = true := by decide +kernel
#print axioms count_orders
end Keng.Order
