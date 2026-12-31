import Floor
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- hpMinus is monster HP minus one. Only the knight strikes first.
structure Foe where
  hpMinus : Nat
  power : Nat
  armor : Nat
  blows : Nat := 1
  first : Nat := 0
  deriving Repr

def foe : Nat → Foe
  | 202 => ⟨54,21,5,1,0⟩
  | 203 => ⟨25,18,6,1,0⟩
  | 205 => ⟨64,8,12,1,0⟩
  | 209 => ⟨27,83,5,2,0⟩
  | 210 => ⟨99,1,1,1,0⟩
  | 211 => ⟨124,1,1,1,0⟩
  | 217 => ⟨27,20,9,1,0⟩
  | 221 => ⟨69,24,8,1,0⟩
  | 226 => ⟨69,30,0,2,1⟩
  | 229 => ⟨99,49,11,1,0⟩
  | 245 => ⟨87,15,18,1,0⟩
  | _ => ⟨0,0,0,0,0⟩

def mirror (t : Nat) : Bool := t == 210 || t == 211
def regular (t a d : Nat) : Nat :=
  let e := foe t
  -- Sturdy mage: the hero always deals one damage when penetrating.
  let rounds := if t = 217 then e.hpMinus else e.hpMinus / (a-e.armor)
  let hit := if t = 205 then e.power else e.power-d
  (rounds + e.first)*e.blows*hit

def copyCost (t delta : Nat) := ((foe t).hpMinus / delta)*delta
def canHit (t a d : Nat) : Bool := (if mirror t then d else (foe t).armor) < a
def bill (t raw q h : Nat) : Nat :=
  if t = 221 then raw + 20*q + h else raw - 10*q
def damage (t a d q h : Nat) : Nat :=
  bill t (if mirror t then copyCost t (a-d) else regular t a d) q h
def angry (t h : Nat) : Nat := (if t = 221 then h/2 else h)+2

-- The relaxed combat can choose a different attack-defense gap in every fight.
def lowestCopy (t : Nat) : Nat → Nat
  | 0 => 9999
  | n+1 => min (lowestCopy t n) (copyCost t (n+1))
def canTry (t a : Nat) : Bool := (if mirror t then 10 else (foe t).armor) < a
def price (t a d q h : Nat) : Nat :=
  bill t (if mirror t then lowestCopy t (a-10) else regular t a d) q h

theorem copy_bound (t n k : Nat) (lo : 0 < k) (hi : k ≤ n) :
    lowestCopy t n ≤ copyCost t k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lowestCopy]
    by_cases e : k=n+1
    · rw [e]; exact Nat.min_le_right _ _
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))

theorem regular_bound {t a d A D : Nat} (p : (foe t).armor < a)
    (ha : a ≤ A) (hd : d ≤ D) : regular t A D ≤ regular t a d := by
  unfold regular
  dsimp only
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_right
    apply Nat.add_le_add_right
    split
    · exact Nat.le_refl _
    · exact Nat.div_le_div_left (by omega) (by omega)
  · split <;> omega

theorem canTry_of_hit {t a d A : Nat} (hit : canHit t a d = true)
    (ha : a ≤ A) (d0 : 10 ≤ d) : canTry t A = true := by
  simp only [canHit, canTry, decide_eq_true_eq] at *
  by_cases u : mirror t = true <;> simp only [u, Bool.false_eq_true, if_true, if_false] at hit ⊢ <;> omega

theorem lower_price {t a d A D j h H : Nat} (hit : canHit t a d = true)
    (ha : a ≤ A) (hd : d ≤ D) (d0 : 10 ≤ d) (hh : h ≤ H) :
    price t A D j h ≤ damage t a d j H := by
  apply (show ∀ {l r : Nat}, l ≤ r → bill t l j h ≤ bill t r j H from by
    intro l r le
    unfold bill
    split <;> omega)
  simp only [canHit,decide_eq_true_eq] at hit
  by_cases u : mirror t = true <;> simp only [u, Bool.false_eq_true, if_true, if_false] at hit ⊢
  · exact copy_bound t (A-10) (a-d) (by omega) (by omega)
  · exact regular_bound hit ha hd

theorem angryMono {t h H : Nat} (hh : h ≤ H) : angry t h ≤ angry t H := by
  unfold angry
  split <;> omega

-- At a non-guard, more shield can only reduce the price.
theorem shieldDiscount {t a d j k h : Nat} (notGuard : t ≠ 221) (le : j ≤ k) :
    price t a d k h ≤ price t a d j h := by
  simp only [price, bill, if_neg notGuard]
  omega

theorem royal_bound {t x y : Nat} (n : mirror t = false) (g : t ≠ 221)
    (hit : (foe t).armor < atk x) (h : x ⊑ y) :
    price t (atk y) (defn y) (gems y) 0 ≤ price t (atk x) (defn x) (gems x) 0 := by
  have e := regular_bound hit (atkMono h) (defMono h)
  have z := gemMono h
  simp only [price, n, Bool.false_eq_true, if_false, bill, if_neg g]
  omega

end Keng
