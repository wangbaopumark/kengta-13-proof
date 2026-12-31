import Requests
open Keng
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Keng.Packed

structure Site where
  cell : Nat
  value : Nat
  view : Nat
  deriving DecidableEq
def rocks : List Site := [
  ⟨4,1,0xc00d0024094⟩,
  ⟨9,1,0x800b004403f01e80⟩,
  ⟨13,1,0x10010014006087⟩,
  ⟨14,1,0x100d00d4026097⟩,
  ⟨17,1,0xc00d0064094⟩,
  ⟨18,1,0x80060080⟩,
  ⟨23,1,0x800b004403f01e80⟩,
  ⟨25,1,0x800b004403f01e80⟩,
  ⟨31,1,0x4007c03d0064094⟩,
  ⟨33,1,0x400700780100080⟩,
  ⟨40,1,0x30030014006080⟩,
  ⟨41,1,0x1801e0070010000080⟩,
  ⟨42,1,0x1801e00e00d0024094⟩,
  ⟨43,1,0x1001c00d0024094⟩,
  ⟨44,1,0x400700780380000080⟩,
  ⟨46,1,0x2002801401f00780000080⟩,
  ⟨48,1,0xb00bc04403f00280⟩,
  ⟨51,1,0x4003001800b004403f00280⟩,
  ⟨56,1,0x7807e01e0000000080⟩,
  ⟨60,1,0x2002803401c00400000080⟩,
  ⟨61,1,0x1001c00b003000000000080⟩,
  ⟨63,1,0x5003c01a00b004403f00280⟩,
  ⟨67,1,0x2802c01a01f0060000000080⟩,
  ⟨68,1,0x2003801e0060000000080⟩,
  ⟨69,1,0x1801e00700100000000000080⟩,
  ⟨70,1,0x1801e00e00700100000000080⟩,
  ⟨71,1,0x3002c01400400000000080⟩,
  ⟨73,1,0x1801a006801400400000000080⟩,
  ⟨84,1,0x3803e00e00000000000000080⟩,
  ⟨88,1,0x7807a01e00a002000000000080⟩,
  ⟨90,1,0x1000c0070030018008000000000080⟩,
  ⟨91,1,0x1001800c00a0030000000000080⟩,
  ⟨92,1,0x400700380080000000000000000080⟩,
  ⟨93,1,0x400700280080000000000000080⟩,
  ⟨95,1,0x3003c01c01e00600000000000000080⟩,
  ⟨96,1,0x2003801e00600000000000000080⟩,
  ⟨97,1,0x3803600b003000000000000000000080⟩,
  ⟨99,1,0x3803601a01a006000000000000000080⟩,
  ⟨100,1,0x2003801a006000000000000000080⟩,
  ⟨101,1,0x40070010000000000000000000080⟩,
  ⟨106,1,0x6004803403f00f00000000000000000000080⟩,
  ⟨109,1,0x3f037c0bc02000000000000000000080⟩,
  ⟨113,1,0xd8012003817605a002000000000000000000080⟩,
  ⟨114,1,0xd80120020160060000000000000000000000080⟩,
  ⟨116,1,0xd801200201600c0040000000000000000000080⟩,
  ⟨118,1,0x6804c01600700100000000000000000000080⟩,
  ⟨121,1,0x4007003c00c00000000000000000000080⟩,
  ⟨122,1,0xb007c03400e002000000000000000000000000080⟩,
  ⟨123,1,0xb007c03403c03600a002000000000000000000080⟩,
  ⟨124,1,0x2003803600a002000000000000000000080⟩,
  ⟨125,1,0xd8012003817604a002000000000000000000080⟩,
  ⟨143,1,0x3002800c00600100000000000000000000000080⟩,
  ⟨145,1,0x1a006804801400400000000000000000000000080⟩,
  ⟨146,1,0xba07e03480d400400000000000000000000000080⟩,
  ⟨150,1,0xb00fc03400c000000000000000000000000000080⟩,
  ⟨152,1,0x780f80120020160040000000000000000000000080⟩,
  ⟨154,1,0xc00f80120020160040000000000000000000000080⟩,
  ⟨155,1,0xc00d80120020160040000000000000000000000080⟩,
  ⟨160,1,0xba07e03400c000000000000000000000000000080⟩,
  ⟨161,1,0xb007c03400c000000000000000000000000000080⟩,
  ⟨163,1,0x7b01fc03400c000000000000000000000000000080⟩]
def beasts : List Site := [
  ⟨2,205,0xc00d0026097⟩,
  ⟨24,209,0x800b004403f01e80⟩,
  ⟨28,217,0x100f00d4026094⟩,
  ⟨34,221,0x900bc04603f00280⟩,
  ⟨49,202,0x1001c00a00b004403f00280⟩,
  ⟨52,221,0x800c00a0030010014006080⟩,
  ⟨53,226,0x800c01a01f0070000000080⟩,
  ⟨58,211,0x2002c01700700380000080⟩,
  ⟨74,210,0x1801a01e00a002000000000080⟩,
  ⟨76,209,0x4007003c01a00a000000000080⟩,
  ⟨79,203,0x3802c00a0030000000000080⟩,
  ⟨81,226,0x1e01e80780000000000000080⟩,
  ⟨85,205,0x3803601a01b006801400400000000080⟩,
  ⟨94,209,0x3003c00e00200000000000000000080⟩,
  ⟨102,226,0xd801200201600e0070010000000000000000080⟩,
  ⟨104,210,0x800c00600700180000000000000000000080⟩,
  ⟨120,221,0x6004803403c00c00000000000000000000080⟩,
  ⟨131,205,0x2006804c01600500000000000000000000000080⟩,
  ⟨134,203,0xb007e03480f400400000000000000000000000080⟩,
  ⟨137,202,0xb0dfc13403c160040000000000000000000000080⟩,
  ⟨140,210,0x400f80120020160040000000000000000000000080⟩,
  ⟨151,226,0x780dc0120020160040000000000000000000000080⟩,
  ⟨157,202,0x1b006800800000000000000000000000000000080⟩,
  ⟨166,217,0xf80f80100000000000000000000000000000000080⟩]
def describe (p : Nat) : Site := ⟨p,tile p,sight p⟩
theorem rock_table : rocks = (cells 1).map describe := by decide +kernel
theorem mob_table : beasts = foes.map describe := by decide +kernel

def single (x i : Nat) := Nat.land (Nat.shiftRight x i) 1
theorem count_cons (x i : Nat) (xs : List Nat) :
    count x (i::xs) = single x i + count x xs := by
  have w : x.testBit i = decide ((x >>> i) % 2 = 1) := by
    rw [← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]
  unfold count
  rw [List.filter_cons,w]
  change _ = ((x >>> i) &&& 1) + _
  rw [Nat.and_one_is_mod]
  split <;> simp only [List.length_cons,decide_eq_true_eq] at * <;> omega
theorem count_nil (x : Nat) : count x [] = 0 := rfl

def quick27 (x : Nat) := single x 0 + single x 10 + single x 32 + single x 45 + single x 55 + single x 75 + single x 103 + single x 105 + single x 148 + single x 156
def quick28 (x : Nat) := single x 12 + single x 54 + single x 64 + single x 78 + single x 112 + single x 153
def quick29 (x : Nat) := single x 22 + single x 89 + single x 108
def quick31 (x : Nat) := single x 38 + single x 65 + single x 159 + single x 167
def quick32 (x : Nat) := single x 1 + single x 21 + single x 77 + single x 82 + single x 87 + single x 107 + single x 117 + single x 165
def quick33 (x : Nat) := single x 57
def quick34 (x : Nat) := single x 26
def quick47 (x : Nat) := single x 30 + single x 47 + single x 110 + single x 147
def quick49 (x : Nat) := single x 11 + single x 83 + single x 130 + single x 149 + single x 164

def sumFast (x : Nat) : Totals :=
  ⟨10 + quick27 x, 10+quick28 x, quick29 x,
    200 + 25*quick31 x + 75*quick32 x + 18*quick33 x + 178*quick34 x, quick47 x,quick49 x⟩

theorem calc27 (x : Nat) : quick27 x = count x (cells 27) := by
  rw [show cells 27 = [0,10,32,45,55,75,103,105,148,156] from by decide +kernel]
  simp only [quick27, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc28 (x : Nat) : quick28 x = count x (cells 28) := by
  rw [show cells 28 = [12,54,64,78,112,153] from by decide +kernel]
  simp only [quick28, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc29 (x : Nat) : quick29 x = count x (cells 29) := by
  rw [show cells 29 = [22,89,108] from by decide +kernel]
  simp only [quick29, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc31 (x : Nat) : quick31 x = count x (cells 31) := by
  rw [show cells 31 = [38,65,159,167] from by decide +kernel]
  simp only [quick31, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc32 (x : Nat) : quick32 x = count x (cells 32) := by
  rw [show cells 32 = [1,21,77,82,87,107,117,165] from by decide +kernel]
  simp only [quick32, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc33 (x : Nat) : quick33 x = count x (cells 33) := by
  rw [show cells 33 = [57] from by decide +kernel]
  simp only [quick33, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc34 (x : Nat) : quick34 x = count x (cells 34) := by
  rw [show cells 34 = [26] from by decide +kernel]
  simp only [quick34, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc47 (x : Nat) : quick47 x = count x (cells 47) := by
  rw [show cells 47 = [30,47,110,147] from by decide +kernel]
  simp only [quick47, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem calc49 (x : Nat) : quick49 x = count x (cells 49) := by
  rw [show cells 49 = [11,83,130,149,164] from by decide +kernel]
  simp only [quick49, count_cons, count_nil, Nat.add_zero, Nat.add_assoc]
theorem sumFast_eq (x : Nat) : sumFast x = totals x := by
  simp only [sumFast,totals,calc27,calc28,calc29,calc31,calc32,calc33,calc34,calc47,calc49]
theorem red_view : sight 20 = 0x800b004603f00280 := by decide +kernel
#print axioms sumFast_eq

end Keng.Packed
