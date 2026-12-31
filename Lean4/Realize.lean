import Examples
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem x0 : outcome example00 = some (13,orders[0]) := by decide +kernel
private theorem x1 : outcome example01 = some (13,orders[1]) := by decide +kernel
private theorem x2 : outcome example02 = some (13,orders[2]) := by decide +kernel
private theorem x3 : outcome example03 = some (13,orders[3]) := by decide +kernel
private theorem x4 : outcome example04 = some (13,orders[4]) := by decide +kernel
private theorem x5 : outcome example05 = some (13,orders[5]) := by decide +kernel
private theorem x6 : outcome example06 = some (13,orders[6]) := by decide +kernel
private theorem x7 : outcome example07 = some (13,orders[7]) := by decide +kernel
private theorem x8 : outcome example08 = some (13,orders[8]) := by decide +kernel
private theorem x9 : outcome example09 = some (13,orders[9]) := by decide +kernel
private theorem x10 : outcome example10 = some (13,orders[10]) := by decide +kernel
private theorem x11 : outcome example11 = some (13,orders[11]) := by decide +kernel
private theorem x12 : outcome example12 = some (13,orders[12]) := by decide +kernel
private theorem x13 : outcome example13 = some (13,orders[13]) := by decide +kernel
private theorem x14 : outcome example14 = some (13,orders[14]) := by decide +kernel
private theorem x15 : outcome example15 = some (13,orders[15]) := by decide +kernel
private theorem x16 : outcome example16 = some (13,orders[16]) := by decide +kernel
private theorem x17 : outcome example17 = some (13,orders[17]) := by decide +kernel
private theorem x18 : outcome example18 = some (13,orders[18]) := by decide +kernel
private theorem x19 : outcome example19 = some (13,orders[19]) := by decide +kernel
private theorem x20 : outcome example20 = some (13,orders[20]) := by decide +kernel
private theorem x21 : outcome example21 = some (13,orders[21]) := by decide +kernel
private theorem x22 : outcome example22 = some (13,orders[22]) := by decide +kernel
private theorem x23 : outcome example23 = some (13,orders[23]) := by decide +kernel
private theorem x24 : outcome example24 = some (13,orders[24]) := by decide +kernel
private theorem x25 : outcome example25 = some (13,orders[25]) := by decide +kernel
private theorem x26 : outcome example26 = some (13,orders[26]) := by decide +kernel
private theorem x27 : outcome example27 = some (13,orders[27]) := by decide +kernel

theorem example_check : examples.map outcome = orders.map (fun w => some (13,w)) := by
  simp only [examples,List.map,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27]
  rfl

theorem realized {w : Word} (h : w ∈ orders) : ∃ ks, outcome ks = some (13,w) := by
  have ex : some (13,w) ∈ examples.map outcome := example_check.symm ▸
    List.mem_map.mpr ⟨w,h,rfl⟩
  obtain ⟨ks,_,a⟩ := List.mem_map.mp ex
  exact ⟨ks,a⟩

#print axioms realized
end Keng.Order
