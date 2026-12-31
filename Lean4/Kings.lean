import Steps
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

variable {s : Player} {r : Row} {p : Nat} {P : Row → Prop}

theorem red_paid (s : Player) : hitLoss s 245 = red s.used := by
  simp [hitLoss, red, price, damage, mirror, bill]
theorem black_paid (s : Player) : hitLoss s 229 = black s.used := by
  simp [hitLoss, black, price, damage, mirror, bill]

theorem Fits.openRed (f : Fits s r)
    (edge : edgeLaw s.pos 20) (newR : ¬ Has s.used 20)
    (hit : canHit (tile 20) (atk s.used) (defn s.used) = true) :
    Fits (fight s 20) (grow r 20) := by
  have ha : 19 ≤ atk s.used := by
    rw [redTile] at hit
    simp [canHit, mirror, foe] at hit
    omega
  have z := redTile
  have v := f.visible edge (by omega) (by omega) (by omega)
  have b : ¬ Has s.used 7 := fun h => newR (f.passed h)
  refine ⟨f.pos, f.iron, via f.spot (leftSub _ _), via (markBound f.seen v) (leftSub _ _), ?_,
    fun _ => marked.mpr (.inr rfl), fun he => markSub _ _ _ (f.blackOn he),
    fun _ => marked.mpr (.inr rfl), fun _ => Nat.le_trans ha (atkMono (markSub _ _)),
    ?_, f.digs, f.bombs, ?_, Nat.le_trans f.green (gemMono (markSub _ _)),?_,?_,
    Nat.le_trans f.axesOK (axeMono (markSub _ _)),Nat.le_trans f.bombsOK (bombMono (markSub _ _))⟩
  · intro i hi
    rcases marked.mp hi with q|q
    · exact via (f.trail i q) (leftSub _ _)
    · rw [←q]; exact rightSub _ _
  · have e := f.pay
    unfold receipts at e
    change r.cost + (s.redBill + hitLoss s (tile 20) + s.blackBill) ≤ s.spent + hitLoss s (tile 20)
    omega
  · change r.hate ≤ angry (tile 20) s.hate
    have e := f.hate
    simp [redTile,angry]; omega
  · intro _
    change red (mark s.used 20) ≤ s.redBill + hitLoss s (tile 20)
    rw [redTile,red_paid]
    exact Nat.le_trans (redDown (markSub s.used 20) ha) (Nat.le_add_left _ _)
  · intro h
    exact False.elim (b ((marked.mp h).resolve_right (by decide)))

theorem Fits.throughRed (f : Fits s r) (a : Envelope P) (pr : P r)
    (edge : edgeLaw s.pos 20) (newR : ¬ Has s.used 20)
    (hit : canHit (tile 20) (atk s.used) (defn s.used) = true) :
    Within P (fight s 20) := by
  have ha : 19 ≤ atk s.used := by
    rw [redTile] at hit
    simp [canHit, mirror, foe] at hit
    omega
  have z := redTile
  have v := f.visible edge (by omega) (by omega) (by omega)
  exact (f.openRed edge newR hit).enter (a.redGate r pr v (Nat.le_trans ha (atkMono f.seen)))

theorem Fits.throughBlack (f : Fits s r) (edge : edgeLaw s.pos 7)
    (_newB : ¬ Has s.used 7) : Fits (fight s 7) r := by
  have g := f.redOn (edge.2.1 rfl)
  have ha := f.armed g
  have z := blackTile
  have v := f.visible edge (by omega) (by omega) (by omega)
  refine ⟨f.pos,f.iron,f.spot,markBound f.seen v,?_,
    fun _ => markSub _ _ _ g, fun _ => marked.mpr (.inr rfl), fun _ => markSub _ _ _ g,
    fun _ => Nat.le_trans ha (atkMono (markSub _ _)),?_,f.digs,f.bombs,?_,
    Nat.le_trans f.green (gemMono (markSub _ _)),?_,?_,
    Nat.le_trans f.axesOK (axeMono (markSub _ _)),Nat.le_trans f.bombsOK (bombMono (markSub _ _))⟩
  · intro i hi
    rcases marked.mp hi with q|q
    · exact f.trail i q
    · rw [←q]
      exact via (inside_ok.mp (edge.2.2.2 (.inr (.inr (.inl rfl))))) f.spot
  · have e := f.pay
    unfold receipts at e
    change r.cost + (s.redBill + (s.blackBill + hitLoss s (tile 7))) ≤ s.spent + hitLoss s (tile 7)
    omega
  · change r.hate ≤ angry (tile 7) s.hate
    have e := f.hate
    simp [blackTile,angry]; omega
  · intro _
    exact Nat.le_trans (redDown (markSub s.used 7) ha) (f.rp g)
  · intro _
    change black (mark s.used 7) ≤ s.blackBill + hitLoss s (tile 7)
    rw [blackTile,black_paid]
    exact Nat.le_trans (blackDown (markSub s.used 7) ha) (Nat.le_add_left _ _)

end Keng
