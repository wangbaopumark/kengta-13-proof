import Checker
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- Pure decoder. The checker is sound for every possible Book, even one
-- that did not come from this decoder.
def number (s : ByteArray) (start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => byteDigit s start + 64 * number s (start+1) k

def decodeEntry (s : ByteArray) (i : Nat) : Entry :=
  let p := i*38
  let area := number s p 29
  let v := address s (p+29)
  let offset := number s (p+33) 5
  let r : Row := ⟨area, v%1024, v/1024%8, v/8192%8, v/65536%32, v/2097152%4⟩
  ⟨r, 0 < v/8388608, offset⟩

def loadBook (s l : ByteArray) : Book :=
  ⟨Array.ofFn (n:=s.size / 38) (fun i => decodeEntry s i.val), l⟩

end Keng
