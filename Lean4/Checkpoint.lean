import Simulation
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

namespace Checkpoint
-- A lower bound obtained by propagating a hypothetical discount through
-- the very same closure invariant. No extra table, query or search here.
variable {P : Row → Prop} {x l b p d : Nat}
def Cheap (P : Row → Prop) (x l b : Nat) : Prop :=
  ∃ r, P r ∧ x ⊑ r.area ∧ r.cost ≤ l ∧ r.usedB ≤ b ∧ r.minQ ≤ gems r.area

theorem propagate {u : Row} (s : Protected P u) (xa : x ⊑ u.area)
    (ll : u.cost ≤ l) (bb : u.usedB ≤ b) (qq : u.minQ ≤ gems u.area) :
    Cheap P x l b := by
  obtain ⟨t,pt,c⟩ := s
  exact ⟨t,pt,via xa c.area,Nat.le_trans c.cost ll,Nat.le_trans c.usedB bb,
    Nat.le_trans c.minQ (Nat.le_trans qq (gemMono c.area))⟩

def freeTest (x b p : Nat) : Prop := p ∈ foes ∧ Has x p ∧ b < bombs x
instance (x b p : Nat) : Decidable (freeTest x b p) := by unfold freeTest Has; infer_instance

theorem bomb (env : Envelope P) (s : Cheap P x l b) (w : freeTest x b p) :
    Cheap P (x ||| sight p) l (b+1) := by
  obtain ⟨r,pr,sub,pay,bp,q⟩ := s
  have cap := Nat.lt_of_le_of_lt bp (Nat.lt_of_lt_of_le w.2.2 (bombMono sub))
  have a := env.bomb r pr p w.1 (sub p w.2.1) cap
  exact propagate a (unionSub (via sub (leftSub _ _)) (rightSub _ _)) pay
    (Nat.succ_le_succ bp) (Nat.le_trans q (gemMono (leftSub _ _)))

def paidTest (x l p d : Nat) : Prop :=
  p ∈ foes ∧ Has x p ∧ tile p ≠ 221 ∧ canHit (tile p) (atk x) (defn x) = true ∧
  damage (tile p) (atk x) (defn x) (gems x) 0 ≤ d ∧ l+d < income x

instance (x l p d : Nat) : Decidable (paidTest x l p d) := by unfold paidTest Has; infer_instance

theorem hit (env : Envelope P) (s : Cheap P x l b) (w : paidTest x l p d) :
    Cheap P (x ||| sight p) (l+d) b := by
  obtain ⟨r,pr,sub,pay,bp,q⟩ := s
  obtain ⟨enemy,vis,nGuard,can,cheap,alive⟩ := w
  have d0 : 10 ≤ defn x := Nat.le_add_right _ _
  have lower := lower_price (j:=gems x) (h:=0) (H:=0) can (atkMono sub) (defMono sub) d0 (Nat.le_refl _)
  have gg := shieldDiscount (a:=atk r.area) (d:=defn r.area) (h:=0) nGuard (gemMono sub)
  have billMax : fee r p (gems r.area) ≤ d := by
    have bound := Nat.le_trans gg (Nat.le_trans lower cheap)
    simpa only [fee,price,bill,if_neg nGuard] using bound
  have cost := Nat.add_le_add pay billMax
  have survives := Nat.lt_of_le_of_lt cost (Nat.lt_of_lt_of_le alive (payMono sub))
  have a := env.battle r pr p enemy (sub p vis) (canTry_of_hit can (atkMono sub) d0)
    _ q (Nat.le_refl _) survives
  exact propagate a (unionSub (via sub (leftSub _ _)) (rightSub _ _)) cost bp
    (gemMono (leftSub _ _))

def viewOf (ps : List Nat) : Nat := ps.foldr (fun i m => sight i ||| m) 0

theorem over {s : Player} {r : Row} (f : Fits s r) {ps : List Nat}
    (seen : ∀ p ∈ ps, Has s.used p) : viewOf ps ⊑ r.area := by
  induction ps with
  | nil => exact zeroSub _
  | cons a ps ih =>
    exact unionSub (f.trail a (seen a List.mem_cons_self))
      (ih fun i hi => seen i (List.mem_cons_of_mem _ hi))

-- Only these eight tiles are needed; other actions and the timing of
-- pickups are unrestricted. The two wall alternatives both qualify.
def landmarks : List Nat := [123,14,106,58,74,24,81,79]
def base := viewOf landmarks
def bat := base ||| sight 131
def bones := bat ||| sight 76
def path := bones ||| sight 137
def gem := path ||| sight 157
def rider := gem ||| sight 151
def aim := rider ||| sight 53

theorem numbers :
    paidTest base 505 131 76 ∧ freeTest bat 3 76 ∧ paidTest bones 581 137 0 ∧
    paidTest path 581 157 0 ∧ paidTest gem 581 151 98 ∧ freeTest rider 4 53 ∧
    atk aim = 19 ∧ income aim = 1071 ∧ red aim = 0 ∧ black aim = 378 := by
  decide +kernel

theorem impossible (env : Envelope P) (h : Cheap P base 505 3) : False := by
  obtain ⟨one,two,three,four,five,six,atk19,hp,rc,bc⟩ := numbers
  have a : Cheap P bat 581 3 := hit env h one
  have b : Cheap P bones 581 4 := bomb env a two
  have c : Cheap P path 581 4 := hit env b three
  have d : Cheap P gem 581 4 := hit env c four
  have e : Cheap P rider 679 4 := hit env d five
  have f : Cheap P aim 679 5 := bomb env e six
  obtain ⟨r,hr,sub,cheap,_⟩ := f
  have high : 19 ≤ atk aim := Nat.le_of_eq atk19.symm
  have test := (env.kings _ hr (Nat.le_trans high (atkMono sub))).1
  have redCost := redDown sub high
  have blackCost := blackDown sub high
  have incomeMax := payMono sub
  omega

def Reached (s : Player) :=
  s.blown ≤ 3 ∧ ∀ p ∈ landmarks, Has s.used p

theorem before (env : Envelope P) {ks : List Nat} {s : Player}
    (run : play initial ks = some s) (h : Reached s) :
    506 ≤ s.spent - receipts s := by
  obtain ⟨r,pr,f⟩ := play_safe env (start_fits.enter env.initial) run
  have low : 506 ≤ r.cost := by
    apply Nat.le_of_not_lt
    intro wrong
    exact impossible env ⟨r,pr,over f h.2,Nat.le_of_lt_succ wrong,
      Nat.le_trans f.bombs h.1,Nat.le_trans f.green (gemMono f.seen)⟩
  have paid := f.pay
  omega

#print axioms before
end Checkpoint

end Keng
