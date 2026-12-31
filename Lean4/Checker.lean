import Requests
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

structure Entry where
  row : Row
  fine : Bool
  offset : Nat
  deriving Inhabited

structure Book where
  entries : Array Entry
  links : ByteArray

def included (u r : Row) : Bool :=
  u.cost ≤ r.cost && u.dug ≤ r.dug && u.usedB ≤ r.usedB &&
  u.hate ≤ r.hate && u.minQ ≤ r.minQ && inside r.area u.area

theorem included_ok {u r : Row} (h : included u r = true) : Covers u r := by
  simp only [included,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨cost,n⟩,b⟩,h⟩,q⟩,area⟩ := h
  exact ⟨inside_ok.mp area,cost,n,b,h,q⟩

def member (b : Book) (r : Row) : Prop :=
  ∃ (i : Nat) (h : i < b.entries.size), b.entries[i].row = r

def offered (b : Book) (i : Nat) (r : Row) : Bool :=
  if h : i < b.entries.size then included b.entries[i].row r else false

theorem offered_ok {b : Book} {i : Nat} {r : Row} (q : offered b i r = true) :
    Protected (member b) r := by
  unfold offered at q
  split at q
  · rename_i h
    exact ⟨_,⟨i,h,rfl⟩,included_ok q⟩
  · contradiction

-- Addresses are suggestions only. Invalid characters/positions may produce
-- arbitrary addresses but cannot bypass the range and dominance checks.
@[inline] def byteDigit (a : ByteArray) (p : Nat) :=
  ((a[p]?).getD 48).toNat - 48
@[inline] def address (a : ByteArray) (p : Nat) :=
  byteDigit a p + 64*byteDigit a (p+1) + 4096*byteDigit a (p+2) + 262144*byteDigit a (p+3)

-- Index 0 is a suggested universal bound at loss >= 751. Even this row is
-- audited, just like every other row. No trust is placed in the cutoff.
def linksOk (b : Book) (r : Row) : Nat → List Row → Bool
  | _, [] => true
  | pos, s::ss =>
    if included r s then linksOk b r pos ss
    else if 751 ≤ s.cost then offered b 0 s && linksOk b r pos ss
    else offered b (address b.links pos) s && linksOk b r (pos+4) ss

def validEntry (b : Book) (e : Entry) : Bool :=
  let v := totals e.row.area
  Priced e.row v && linksOk b e.row e.offset (requests e.row v e.fine)
def checkOne (b : Book) (i : Nat) : Bool :=
  if h : i < b.entries.size then validEntry b b.entries[i] else true
def batch (b : Book) (start len : Nat) : Bool :=
  (List.range' start len).all (checkOne b)
def header (b : Book) (size : Nat) : Bool :=
  b.entries.size ≤ size && offered b 1 startRow

theorem links_ok {b : Book} {r : Row} {k : Nat} {qs : List Row}
    (m : member b r) (h : linksOk b r k qs = true) : ∀ s ∈ qs, Protected (member b) s := by
  induction qs generalizing k with
  | nil => simp
  | cons s ss ih =>
    intro t ht
    rw [linksOk] at h
    split at h
    · rename_i q
      rcases List.mem_cons.mp ht with rfl|he
      · exact ⟨r,m,included_ok q⟩
      · exact ih h t he
    split at h <;> rw [Bool.and_eq_true] at h
    · rcases List.mem_cons.mp ht with rfl|he
      · exact offered_ok h.1
      · exact ih h.2 t he
    · rcases List.mem_cons.mp ht with rfl|he
      · exact offered_ok h.1
      · exact ih h.2 t he

theorem batch_ok {b : Book} {start len i : Nat}
    (h : batch b start len = true) (lo : start ≤ i) (hi : i < start + len) :
    checkOne b i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)

theorem certified {b : Book} {n : Nat} (first : header b n = true)
    (ok : ∀ i < n, checkOne b i = true) : Envelope (member b) := by
  simp only [header,Bool.and_eq_true,decide_eq_true_eq] at first
  have trusted : ∀ r, member b r → ∃ f, Priced r (totals r.area) = true ∧
      ∀ s ∈ requests r (totals r.area) f, Protected (member b) s := by
    rintro _ ⟨i,h,rfl⟩
    have v := ok i (Nat.lt_of_lt_of_le h first.1)
    rw [checkOne,dif_pos h] at v
    simp only [validEntry,Bool.and_eq_true] at v
    exact ⟨_,v.1,links_ok ⟨i,h,rfl⟩ v.2⟩
  refine ⟨offered_ok first.2,?_,?_,?_,?_,?_⟩
  · intro r hr a
    obtain ⟨_,h,_⟩ := trusted r hr
    exact price_ok h a
  · intro r hr v a
    obtain ⟨_,_,h⟩ := trusted r hr
    exact h _ (red_request v a)
  · intro r hr p w v a
    obtain ⟨_,_,h⟩ := trusted r hr
    exact h _ (dig_request w v a)
  · intro r hr p w v a
    obtain ⟨_,_,h⟩ := trusted r hr
    exact h _ (bomb_request w v a)
  · intro r hr p w v a j lo hi pay
    obtain ⟨f,_,h⟩ := trusted r hr
    obtain ⟨s,m,c⟩ := combat_request (f:=f) w v a lo hi pay
    obtain ⟨u,hu,d⟩ := h s m
    exact ⟨u,hu,d.trans c⟩

#print axioms certified

end Keng
