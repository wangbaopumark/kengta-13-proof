import Pattern
namespace Keng.Order
set_option maxRecDepth 65536
set_option maxHeartbeats 0

-- Candidate suffix sets. They must satisfy the local implications of Guide.
def catalog : Nat → List Word
  | 0 => []
  | 1 => orders
  | 2 => [orders[23].drop 1, orders[22].drop 1, orders[21].drop 1, orders[20].drop 1, orders[7].drop 1, orders[6].drop 1, orders[5].drop 1, orders[4].drop 1, orders[3].drop 1, orders[2].drop 1, orders[1].drop 1, orders[0].drop 1, orders[15].drop 1, orders[14].drop 1, orders[13].drop 1, orders[12].drop 1, orders[11].drop 1, orders[10].drop 1, orders[9].drop 1, orders[8].drop 1, orders[19].drop 1, orders[18].drop 1, orders[17].drop 1, orders[16].drop 1, orders[27].drop 1, orders[26].drop 1, orders[25].drop 1, orders[24].drop 1]
  | 3 => [orders[23].drop 2, orders[22].drop 2, orders[21].drop 2, orders[20].drop 2, orders[7].drop 2, orders[6].drop 2, orders[5].drop 2, orders[4].drop 2, orders[3].drop 2, orders[2].drop 2, orders[1].drop 2, orders[0].drop 2, orders[15].drop 2, orders[14].drop 2, orders[13].drop 2, orders[12].drop 2, orders[11].drop 2, orders[10].drop 2, orders[9].drop 2, orders[8].drop 2, orders[19].drop 2, orders[18].drop 2, orders[17].drop 2, orders[16].drop 2, orders[27].drop 2, orders[26].drop 2, orders[25].drop 2, orders[24].drop 2]
  | 4 => [orders[27].drop 3, orders[26].drop 3, orders[25].drop 3, orders[24].drop 3]
  | 5 => [orders[23].drop 3, orders[22].drop 3, orders[21].drop 3, orders[20].drop 3, orders[7].drop 3, orders[6].drop 3, orders[5].drop 3, orders[4].drop 3, orders[3].drop 3, orders[2].drop 3, orders[1].drop 3, orders[0].drop 3, orders[15].drop 3, orders[14].drop 3, orders[13].drop 3, orders[12].drop 3, orders[11].drop 3, orders[10].drop 3, orders[9].drop 3, orders[8].drop 3, orders[19].drop 3, orders[18].drop 3, orders[17].drop 3, orders[16].drop 3]
  | 6 => [orders[19].drop 4, orders[18].drop 4, orders[17].drop 4, orders[16].drop 4]
  | 7 => [orders[7].drop 4, orders[6].drop 4, orders[5].drop 4, orders[4].drop 4, orders[3].drop 4, orders[2].drop 4, orders[1].drop 4, orders[0].drop 4, orders[15].drop 4, orders[14].drop 4, orders[13].drop 4, orders[12].drop 4, orders[11].drop 4, orders[10].drop 4, orders[9].drop 4, orders[8].drop 4]
  | 8 => [orders[11].drop 5, orders[10].drop 5, orders[9].drop 5, orders[8].drop 5]
  | 9 => [orders[7].drop 5, orders[6].drop 5, orders[5].drop 5, orders[4].drop 5, orders[3].drop 5, orders[2].drop 5, orders[1].drop 5, orders[0].drop 5]
  | 10 => [orders[3].drop 6, orders[2].drop 6, orders[1].drop 6, orders[0].drop 6]
  | 11 => [orders[3].drop 7, orders[2].drop 7, orders[1].drop 7, orders[0].drop 7]
  | 12 => [orders[3].drop 8, orders[2].drop 8, orders[1].drop 8, orders[0].drop 8]
  | 13 => [orders[3].drop 9, orders[2].drop 9, orders[1].drop 9, orders[0].drop 9]
  | 14 => [orders[3].drop 10, orders[2].drop 10, orders[1].drop 10, orders[0].drop 10]
  | 15 => [orders[3].drop 11, orders[2].drop 11, orders[1].drop 11, orders[0].drop 11]
  | 16 => [orders[3].drop 12, orders[2].drop 12]
  | 17 => [orders[1].drop 12, orders[0].drop 12]
  | 18 => [orders[1].drop 13, orders[0].drop 13]
  | 19 => [orders[1].drop 14, orders[0].drop 14]
  | 20 => [orders[1].drop 15, orders[0].drop 15]
  | 21 => [orders[1].drop 16, orders[0].drop 16]
  | 22 => [orders[1].drop 17]
  | 23 => [orders[0].drop 17]
  | 24 => [orders[0].drop 18]
  | 25 => [orders[0].drop 19]
  | 26 => [orders[0].drop 20]
  | 27 => [orders[0].drop 21]
  | 28 => [[]]
  | _ => []

end Keng.Order
