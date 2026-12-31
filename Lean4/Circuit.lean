import Static
open Keng
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Keng.Packed


-- The domain is just an arbitrary natural-valued function. Only the
-- explicitly checked prefix may ever be used as witnesses.
abbrev Pool := Nat → Row
abbrev Table := Nat → Nat
def inPool (a : Pool) (n : Nat) (r : Row) : Prop := ∃ i < n, a i = r

def unpack (z : Nat) : Row :=
  ⟨Nat.land z 0x1ffffffffffffffffffffffffffffffffffffffffff, Nat.land (Nat.shiftRight z 169) 1023,
   Nat.land (Nat.shiftRight z 179) 7, Nat.land (Nat.shiftRight z 182) 7,
   Nat.land (Nat.shiftRight z 185) 31, Nat.land (Nat.shiftRight z 190) 3⟩
def pool (b : Table) : Pool := fun i => unpack (b i)

-- The low 20 bits of k name the next candidate in a row's hint list.
-- Irrelevant bits are ignored. Neither the decoder nor the proposed
-- addresses are axioms or trusted code.
def dominates (u r : Row) : Bool :=
  Nat.ble u.cost r.cost && Nat.ble u.dug r.dug && Nat.ble u.usedB r.usedB &&
  Nat.ble u.hate r.hate && Nat.ble u.minQ r.minQ &&
  Nat.beq (Nat.land r.area u.area) r.area
theorem dominates_ok {r u : Row} (h : dominates u r = true) : Covers u r := by
  simp only [dominates, Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨l,w⟩,b⟩,h⟩,q⟩,e⟩ := h
  exact ⟨inside_ok.mp (beq_iff_eq.mpr e),l,w,b,h,q⟩

abbrev Run := Nat → Bool
abbrev Act := Run → Run
def direct (a : Pool) (n : Nat) (s : Row) (next : Run) (key : Nat) : Bool :=
  if 751 ≤ s.cost then dominates (a 0) s && next key
  else
    let i := Nat.land key 1048575
    (Nat.blt i n && dominates (a i) s) && next (Nat.shiftRight key 20)
def demand (a : Pool) (n : Nat) (s r : Row) (next : Run) (key : Nat) : Bool :=
  if dominates s r then next key else direct a n r next key

-- Detailed rows use the original list of requests, including every j.
def precise (a : Pool) (n : Nat) (r : Row) (xs : List Row) :=
  xs.foldr (demand a n r) (fun _ => true)

-- A coarse row has no minimum hatred. If a newly opened cell adds
-- nothing to the visible set, the row can pay for its own successor.
def checkWord (a : Pool) (n : Nat) (r : Row) (s : Site) (next : Run) (k : Nat) :=
  if r.area.testBit s.cell && !(Nat.beq (Nat.land s.view r.area) s.view) then
    direct a n {r with area := r.area ||| s.view, dug := r.dug+1} next k
  else next k

def checkBeast (a : Pool) (n : Nat) (r : Row) (v : Totals) (s : Site) (next : Run) (k : Nat) :=
  if r.area.testBit s.cell && !(Nat.beq (Nat.land s.view r.area) s.view) then
    let agree := {r with area := r.area ||| s.view}
    let battle := if canTry s.value v.a then
                    let cost := r.cost + price s.value v.a v.d (if s.value=221 then r.minQ else v.q) r.hate
                    if cost < v.hp then direct a n {agree with cost := cost} next else next
                  else next
    if r.usedB < v.b then direct a n {agree with usedB := r.usedB+1} battle k else battle k
  else next k

def checkBare (a : Pool) (n : Nat) (r : Row) (v : Totals) (k : Nat) : Bool :=
  let more := beasts.foldr (checkBeast a n r v) (fun _ => true)
  let wall := if r.dug < v.n then rocks.foldr (checkWord a n r) more else more
  if r.area.testBit 20 && 19 ≤ v.a then
     demand a n r {r with area := r.area ||| 0x800b004603f00280} wall k
  else wall k


def check (b : Table) (n i k : Nat) : Bool :=
  let code := b i
  let r := unpack code
  let v := sumFast r.area
  Priced r v && (if code.testBit 192 || r.hate != 0 then
     precise (pool b) n r (requests r v true) k
    else checkBare (pool b) n r v k)
def series (b : Table) (n : Nat) : Nat → List Nat → Bool
 | _, [] => true
 | i, k::ks => check b n i k && series b n (Nat.succ i) ks


end Keng.Packed
