import Guide
import Circuit
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

abbrev Index := Nat → Card
def inIndex (a : Index) (n : Nat) (c : Card) := ∃ i < n, a i = c

def sameNode (x y : Node) : Bool :=
  Nat.beq x.mask y.mask && Nat.beq x.r.area y.r.area &&
  Nat.beq x.r.cost y.r.cost && Nat.beq x.r.dug y.r.dug &&
  Nat.beq x.r.usedB y.r.usedB && Nat.beq x.r.hate y.r.hate && Nat.beq x.r.minQ y.r.minQ

theorem sameNode_ok {x y : Node} (ok : sameNode x y = true) : x = y := by
  rcases x with ⟨⟨_,_,_,_,_,_⟩,_⟩
  rcases y with ⟨⟨_,_,_,_,_,_⟩,_⟩
  simp only [sameNode,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
  rfl

def follows (a : Card) (h : Hop) (b : Card) : Bool :=
  sameNode b.x h.dest && (b.suffixes.all fun w =>
    a.suffixes.contains (h.act::w) &&
    decide (¬Has a.x.mask 106 → Has b.x.mask 106 →
      h.act = (106,0,0) ∧ boundaryTest b.x = true))

theorem follows_ok {a b : Card} {h : Hop} (e : follows a h b = true) : Supports a h b := by
  simp only [follows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at e
  exact ⟨sameNode_ok e.1,e.2⟩

def endCheck (a : Card) (v : Totals) : Bool :=
  if possible a.x v then
    (a.x.r.cost == 680 && a.x.mask.testBit 106 && a.suffixes.contains [])
  else true

-- A hint below n points to a STRICTLY cheaper row of the large invariant.
-- Other hints refer to an exact node with an independently checked suffix list.
def edgeCheck (p : Packed.Pool) (n : Nat) (g : Index) (m : Nat) (a : Card) (h : Hop) (k : Nat) : Bool :=
  let id := Nat.land k 1048575
  if id < n then
    let u := p id
    Nat.blt u.cost h.dest.r.cost && Packed.dominates u h.dest.r
  else Nat.blt (id-n) m && follows a h (g (id-n))

def edges (p : Packed.Pool) (n : Nat) (g : Index) (m : Nat) (a : Card) : List Hop → Nat → Bool
  | [],_ => true
  | h::rest,k => edgeCheck p n g m a h k && edges p n g m a rest (Nat.shiftRight k 20)

def verify (p : Packed.Pool) (n : Nat) (g : Index) (m i k : Nat) : Bool :=
  let a := g i
  let v := Packed.sumFast a.x.r.area
  endCheck a v && edges p n g m a (hops a.x v) k

def series (p : Packed.Pool) (n : Nat) (g : Index) (m : Nat) : Nat → List Nat → Bool
  | _,[] => true
  | i,k::ks => verify p n g m i k && series p n g m (Nat.succ i) ks

variable {p : Packed.Pool} {n m i j k : Nat} {g : Index} {a : Card}

theorem edges_ok {l : List Hop} (h : edges p n g m a l k = true) :
    ∀ t ∈ l, Cheaper (Packed.inPool p n) t.dest ∨ ∃ b, inIndex g m b ∧ Supports a t b := by
  induction l generalizing k with
  | nil => simp
  | cons t l ih =>
    rw [edges,Bool.and_eq_true] at h
    intro e mem
    rcases List.mem_cons.mp mem with rfl | j
    · have u := h.1
      simp only [edgeCheck] at u
      split at u
      · rename_i small
        simp only [Bool.and_eq_true,Nat.blt_eq] at u
        exact .inl ⟨_,⟨_,small,rfl⟩,Packed.dominates_ok u.2,u.1⟩
      · simp only [Bool.and_eq_true,Nat.blt_eq] at u
        exact .inr ⟨_,⟨_,u.1,rfl⟩,follows_ok u.2⟩
    · exact ih h.2 _ j

def Checked (p : Packed.Pool) (n : Nat) (g : Index) (m i j : Nat) : Prop :=
  ∀ z, i ≤ z → z < j → ∃ h, verify p n g m z h = true

theorem combine (a : Checked p n g m i j) (b : Checked p n g m j k) : Checked p n g m i k := by
  intro z lo hi
  by_cases u : z<j
  · exact a _ lo u
  · exact b _ (by omega) hi

theorem batch (keys : List Nat)
    (ok : (series p n g m i keys && (i+keys.length == j)) = true) : Checked p n g m i j := by
  rw [Bool.and_eq_true,beq_iff_eq] at ok
  induction keys generalizing i with
  | nil =>
    intro z lo hi
    have u : i = j := ok.2
    exact False.elim (Nat.not_lt_of_le lo (u.symm ▸ hi))
  | cons h ks ih =>
    have run := (Bool.and_eq_true _ _).mp (show
      (verify p n g m i h && series p n g m i.succ ks) = true from ok.1)
    have hs : i.succ + ks.length = j := (Nat.succ_add _ _).trans ok.2
    intro z lo hi
    rcases Nat.eq_or_lt_of_le lo with e|e
    · subst z; exact ⟨h,run.1⟩
    · exact ih ⟨run.2,hs⟩ z e hi

theorem certified (a : Checked p n g m 0 m) : Guide (Packed.inPool p n) (inIndex g m) := by
  constructor
  · rintro _ ⟨i,lt,rfl⟩ h
    obtain ⟨key,ok⟩ := a i (Nat.zero_le _) lt
    simp only [verify,Packed.sumFast_eq,Bool.and_eq_true] at ok
    have u := ok.1
    simp only [endCheck,if_pos h,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at u
    exact ⟨u.1.1,u.1.2,u.2⟩
  · rintro _ ⟨i,lt,rfl⟩
    obtain ⟨key,ok⟩ := a i (Nat.zero_le _) lt
    simp only [verify,Packed.sumFast_eq,Bool.and_eq_true] at ok
    exact edges_ok ok.2

#print axioms batch
#print axioms certified
end Keng.Order
