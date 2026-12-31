import Kings
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

variable {s v : Player} {r : Row} {p : Nat} {P : Row → Prop}

theorem contact_safe (a : Envelope P) (f : Fits s r) (pr : P r) (edge : edgeLaw s.pos p)
    (ph : p < 169) (op : Op) (run : contact s p op = some v) : Within P v := by
  cases op with
  | gentle =>
    simp only [contact] at run
    split at run
    · rename_i h
      cases run
      exact ⟨r,pr,f.get edge (Bool.and_eq_true _ _ ▸ h).2⟩
    · contradiction
  | pick =>
    simp only [contact] at run
    split at run
    · rename_i h
      cases run
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have w := h.1.2
      have vis := f.visible edge (by omega) (by omega) (by omega)
      have cap := Nat.lt_of_le_of_lt f.digs (Nat.lt_of_lt_of_le h.2 (axeMono f.seen))
      exact (f.wall edge w h.2).enter (a.pick r pr p (in_walls ph w) vis cap)
    · contradiction
  | bomb =>
    simp only [contact] at run
    split at run
    · rename_i h
      cases run
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨_,w⟩,bn⟩,rn⟩,hb⟩ := h
      have nb := mt (gate ph).1.mpr bn
      have nr := mt (gate ph).2.mpr rn
      have vis := f.visible edge (by omega) (by omega) (by omega)
      have cap := Nat.lt_of_le_of_lt f.bombs (Nat.lt_of_lt_of_le hb (bombMono f.seen))
      exact (f.explode edge w nr nb hb).enter (a.bomb r pr p (in_foes ph w nb nr) vis cap)
    · contradiction
  | walk =>
    simp only [contact] at run
    split at run
    · rename_i e
      subst p
      split at run
      · cases run; exact ⟨r,pr,f.exit edge⟩
      · contradiction
    split at run
    · contradiction
    rename_i notIron
    split at run
    · rename_i ok
      cases run
      exact ⟨r,pr,f.walk ph notIron edge ok⟩
    rename_i notWalk
    split at run
    · rename_i ok
      cases run
      exact ⟨r,pr,f.walkItem ph edge ok⟩
    split at run
    · rename_i hit
      cases run
      have freshP : ¬Has s.used p := fun h => notWalk (.inr h)
      by_cases nr : p = 20
      · subst p; exact f.throughRed a pr edge freshP hit.2.1
      by_cases nb : p = 7
      · subst p; exact ⟨r,pr,f.throughBlack edge freshP⟩
      exact f.coversFight a pr edge ph hit.1 nr nb hit.2.1 hit.2.2
    · contradiction

theorem interact_safe (a : Envelope P) (f : Fits s r) (pr : P r) (e : s.pos ≠ 6)
    {d : Nat} {op : Op} (run : interact s d op = some v) : Within P v := by
  unfold interact at run
  dsimp only at run
  split at run
  · rename_i h
    exact contact_safe a f pr (edge_ok f.pos e f.iron h.1 h.2) h.2 op run
  · contradiction

theorem step_safe (a : Envelope P) (ok : Within P s) {k : Nat}
    (run : step s k = some v) : Within P v := by
  obtain ⟨r,pr,f⟩ := ok
  unfold step at run
  split at run
  · contradiction
  rename_i e
  split at run
  · exact interact_safe a (f.look k) pr e run
  split at run
  · cases run; exact ⟨r,pr,f.look _⟩
  split at run
  · exact interact_safe a f pr e run
  split at run
  · exact interact_safe a f pr e run
  split at run
  · exact interact_safe a f pr e run
  · contradiction

-- No bound on the number of inputs, changes of facing, detours or pauses.
theorem play_safe (a : Envelope P) (ok : Within P s) {ks : List Nat}
    (run : play s ks = some v) : Within P v := by
  induction ks generalizing s with
  | nil => cases run; exact ok
  | cons k ks ih =>
    simp only [play, Option.bind_eq_some] at run
    obtain ⟨u,one,tail⟩ := run
    exact ih (step_safe a ok one) tail

theorem upper (a : Envelope P) (ks : List Nat) (hp : Nat)
    (win : score ks = some hp) : hp ≤ 13 := by
  change ((play initial ks).bind (fun s =>
    if s.pos = 6 then some (life s) else none)) = some hp at win
  rw [Option.bind_eq_some] at win
  obtain ⟨s,run,fin⟩ := win
  split at fin
  · rename_i e
    cases fin
    obtain ⟨r,pr,f⟩ := play_safe a (start_fits.enter a.initial) run
    exact f.finish a pr e
  · contradiction

#print axioms upper

end Keng
