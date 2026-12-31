import Envelope
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

variable {s : Player} {r u : Row} {p : Nat} {P : Row → Prop}

theorem Fits.look (f : Fits s r) (d : Nat) : Fits (withFace s d) r :=
  ⟨f.pos,f.iron,f.spot,f.seen,f.trail,f.redOn,f.blackOn,f.passed,f.armed,
   f.pay,f.digs,f.bombs,f.hate,f.green,f.rp,f.bp,f.axesOK,f.bombsOK⟩

theorem Fits.relocate (f : Fits s r) (ph : p < 169) (e : tile p ≠ 86)
    (a : sight p ⊑ r.area) (redOn : p=20 → Has s.used 20)
    (blackOn : p=7 ∨ p=6 → Has s.used 7) : Fits (moveTo s p) r :=
  ⟨ph,e,a,f.seen,f.trail,redOn,blackOn,f.passed,f.armed,
   f.pay,f.digs,f.bombs,f.hate,f.green,f.rp,f.bp,f.axesOK,f.bombsOK⟩

theorem Fits.walk (f : Fits s r) (ph : p < 169) (e : tile p ≠ 86) (a : edgeLaw s.pos p)
    (ok : tile p = 0 ∨ Has s.used p) : Fits (moveTo s p) r := by
  apply f.relocate ph e
  · rcases ok with h|h
    · exact via (inside_ok.mp (a.2.2.2 (.inl h))) f.spot
    · exact f.trail p h
  · rintro rfl; exact ok.resolve_left (by rw [redTile]; decide)
  · rintro (rfl|q)
    · exact ok.resolve_left (by rw [blackTile]; decide)
    · exact f.blackOn (.inl (a.1 q))

theorem Fits.exit (f : Fits s r) (a : edgeLaw s.pos 6) : Fits (moveTo s 6) r := by
  apply f.relocate (by decide) (by rw [endTile]; decide)
  · exact via (inside_ok.mp (a.2.2.2 (.inr (.inr (.inr rfl))))) f.spot
  · intro e; contradiction
  · exact fun _ => f.blackOn (.inl (a.1 rfl))

theorem Fits.visible (f : Fits s r) (a : edgeLaw s.pos p)
    (z : tile p ≠ 0) (b : tile p ≠ 86) (v : tile p ≠ 90) : Has r.area p :=
  f.spot _ (a.2.2.1 z b (fun i => v (i ▸ endTile)))

-- All non-royal actions can share one argument for disclosure of a new cell.
def changeAt (s : Player) (p n b h l : Nat) : Player :=
  {s with used := mark s.used p, digs := n, blown := b, hate := h, spent := s.spent+l}

theorem Fits.regularStep (f : Fits s r) (nr : p ≠ 20) (nb : p ≠ 7)
    (vis : Has r.area p) (old : r.area ⊑ u.area) (newArea : sight p ⊑ u.area)
    {n b h l : Nat} (cn : u.dug ≤ n) (cb : u.usedB ≤ b) (ch : u.hate ≤ h)
    (cl : u.cost ≤ r.cost+l) (cq : u.minQ ≤ gems s.used)
    (an : n ≤ axes s.used) (bb : b ≤ Keng.bombs s.used) :
    Fits (changeAt s p n b h l) u := by
  refine ⟨f.pos, f.iron, via f.spot old, via (markBound f.seen vis) old, ?_,
    fun e => markSub _ _ _ (f.redOn e), fun e => markSub _ _ _ (f.blackOn e),
    ?_, ?_, ?_, cn,cb,ch,Nat.le_trans cq (gemMono (markSub _ _)), ?_, ?_,
    Nat.le_trans an (axeMono (markSub _ _)),Nat.le_trans bb (bombMono (markSub _ _))⟩
  · intro i hi
    rcases marked.mp hi with a | rfl
    · exact via (f.trail i a) old
    · exact newArea
  · intro q
    exact markSub _ _ _ (f.passed ((marked.mp q).resolve_right nb))
  · intro q
    exact Nat.le_trans (f.armed ((marked.mp q).resolve_right nr)) (atkMono (markSub _ _))
  · have e := f.pay
    change u.cost + receipts s ≤ s.spent+l
    omega
  · intro hr
    have g := (marked.mp hr).resolve_right nr
    exact Nat.le_trans (redDown (markSub _ _) (f.armed g)) (f.rp g)
  · intro hb
    have g := (marked.mp hb).resolve_right nb
    exact Nat.le_trans (blackDown (markSub _ _) (f.armed (f.passed g))) (f.bp g)

theorem Fits.get (f : Fits s r) (a : edgeLaw s.pos p) (ok : item p = true) :
    Fits (pickup s p) r := by
  have e := ok
  simp only [item,Bool.and_eq_true,decide_eq_true_eq] at e
  have v := f.visible a (by omega) (by omega) (by omega)
  have nr : p ≠ 20 := by intro he; rw [he,redTile] at e; omega
  have nb : p ≠ 7 := by intro he; rw [he,blackTile] at e; omega
  exact f.regularStep (l:=0) nr nb v (subSelf r.area)
    (via (inside_ok.mp (a.2.2.2 (.inr (.inl ok)))) f.spot)
    f.digs f.bombs f.hate (Nat.le_refl _) f.green f.axesOK f.bombsOK

theorem Fits.walkItem (f : Fits s r) (ph : p < 169) (a : edgeLaw s.pos p) (ok : item p = true) :
    Fits (moveTo (pickup s p) p) r := by
  have w := ok
  simp [item] at w
  apply (f.get a ok).walk ph (by omega) a
  exact .inr (marked.mpr (.inr rfl))

theorem Fits.wall (f : Fits s r) (a : edgeLaw s.pos p) (w : tile p = 1) (tool : s.digs < axes s.used) :
    Fits (dig s p) (wallNext r p) := by
  have v := f.visible a (by omega) (by omega) (by omega)
  have nr : p ≠ 20 := by intro he; rw [he,redTile] at w; contradiction
  have nb : p ≠ 7 := by intro he; rw [he,blackTile] at w; contradiction
  exact f.regularStep (u:=wallNext r p) (l:=0) nr nb v (leftSub _ _) (rightSub _ _)
    (Nat.succ_le_succ f.digs) f.bombs f.hate (Nat.le_refl _) f.green tool f.bombsOK

theorem Fits.explode (f : Fits s r) (a : edgeLaw s.pos p) (w : 200 ≤ tile p)
    (nr : p ≠ 20) (nb : p ≠ 7) (tool : s.blown < Keng.bombs s.used) :
    Fits (blast s p) (bombNext r p) := by
  have v := f.visible a (by omega) (by omega) (by omega)
  exact f.regularStep (u:=bombNext r p) (l:=0) nr nb v (leftSub _ _) (rightSub _ _)
    f.digs (Nat.succ_le_succ f.bombs) f.hate (Nat.le_refl _) f.green f.axesOK tool

theorem Fits.coversFight (f : Fits s r) (a : Envelope P) (pr : P r)
    (edge : edgeLaw s.pos p) (ph : p < 169) (w : 200 ≤ tile p)
    (nr : p ≠ 20) (nb : p ≠ 7)
    (hit : canHit (tile p) (atk s.used) (defn s.used) = true)
    (alive : hitLoss s (tile p) < life s) : Within P (fight s p) := by
  have v := f.visible edge (by omega) (by omega) (by omega)
  have d0 : 10 ≤ defn s.used := Nat.le_add_right _ _
  have hit' := canTry_of_hit hit (atkMono f.seen) d0
  have l : fee r p (gems s.used) ≤ hitLoss s (tile p) :=
    lower_price hit (atkMono f.seen) (defMono f.seen) d0 f.hate
  have al : r.cost + fee r p (gems s.used) < income r.area := by
    have k := f.pay
    have t := payMono f.seen
    unfold life at alive
    omega
  have c := a.battle r pr p (in_foes ph w nb nr) v hit' _ f.green (gemMono f.seen) al
  apply Fits.enter _ c
  simp only [fight,if_neg nr,if_neg nb]
  exact f.regularStep (u:=combatNext r p (gems s.used)) (l:=hitLoss s (tile p))
    nr nb v (leftSub _ _) (rightSub _ _) f.digs f.bombs (angryMono f.hate)
    (Nat.add_le_add_left l _) (Nat.le_refl _) f.axesOK f.bombsOK

end Keng
