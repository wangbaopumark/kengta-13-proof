import Game
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- Reducing already incurred damage cannot invalidate an accepted input.
-- Damage in this tower depends on stats, not on remaining life.
def refund (s : Player) (d : Nat) : Player := {s with spent:=s.spent-d}
variable {s u : Player} {d p : Nat}

theorem refund_life (s : Player) (d : Nat) : life s ≤ life (refund s d) := by
  change income s.used - s.spent ≤ income s.used - (s.spent-d)
  omega

theorem refund_fight (hd : d ≤ s.spent) (p : Nat) :
    fight (refund s d) p = refund (fight s p) d := by
  have eq : s.spent - d + hitLoss s (tile p) = s.spent + hitLoss s (tile p) - d := by omega
  simp only [fight,show hitLoss (refund s d) (tile p) = hitLoss s (tile p) from rfl]
  split
  · simp only [refund, pickup,eq]
  split <;> simp only [refund,pickup,eq]

theorem refund_contact (hd : d ≤ s.spent) {op : Op} (run : contact s p op = some u) :
    d ≤ u.spent ∧ contact (refund s d) p op = some (refund u d) := by
  have hp := refund_life s d
  cases op with
  | gentle | pick | bomb =>
    simp only [contact] at run ⊢
    split at run
    · rename_i h
      cases run
      first
      | rw [if_pos (show canTake (refund s d) p = true from h)]
      | simp only [refund,fresh] at h ⊢; rw [if_pos h]
      exact ⟨hd,rfl⟩
    · contradiction
  | walk =>
    simp only [contact] at run ⊢
    split at run
    · rename_i e
      rw [if_pos e]
      split at run
      · rename_i ok
        cases run
        rw [if_pos (Nat.lt_of_lt_of_le ok hp)]
        exact ⟨hd,rfl⟩
      · contradiction
    rename_i ne
    rw [if_neg ne]
    split at run
    · contradiction
    rename_i ni
    rw [if_neg ni]
    rw [show (refund s d).used = s.used from rfl]
    split at run
    · rename_i ok
      cases run
      rw [if_pos ok]
      exact ⟨hd,rfl⟩
    rename_i no
    rw [if_neg no]
    split at run
    · rename_i ok
      cases run
      rw [if_pos ok]
      exact ⟨hd,rfl⟩
    rename_i nr
    rw [if_neg nr]
    split at run
    · rename_i ok
      cases run
      refine ⟨?_,?_⟩
      · have hb : (fight s p).spent = s.spent + hitLoss s (tile p) := by
          unfold fight; dsimp only; split; rfl; split <;> rfl
        rw [hb];omega
      · have h := Nat.lt_of_lt_of_le ok.2.2 hp
        rw [if_pos ⟨ok.1,ok.2.1,h⟩,refund_fight hd]
    · contradiction

theorem refund_interact (hd : d ≤ s.spent) {op : Op} {dir : Nat}
    (run : interact s dir op = some u) :
    d ≤ u.spent ∧ interact (refund s d) dir op = some (refund u d) := by
  simp only [interact] at run ⊢
  split at run
  · rename_i e
    rw [show (refund s d).pos = s.pos from rfl,if_pos e]
    exact refund_contact hd run
  · contradiction

theorem takeDir_refund (s : Player) (d : Nat) (ds : List Nat) :
    takeDir (refund s d) ds = takeDir s ds := by
  induction ds with
  | nil => rfl
  | cons dir ds ih =>
    simp only [takeDir,ih,show (refund s d).pos = s.pos from rfl,
      show canTake (refund s d) = canTake s from rfl]

theorem refund_step (hd : d ≤ s.spent) {k : Nat} (run : step s k = some u) :
    d ≤ u.spent ∧ step (refund s d) k = some (refund u d) := by
  simp only [step] at run ⊢
  simp only [show (refund s d).pos=s.pos from rfl,show (refund s d).face=s.face from rfl,
    takeDir_refund]
  split at run
  · contradiction
  rename_i he
  rw [if_neg he]
  split at run
  · rename_i e
    rw [if_pos e]
    exact refund_interact (s:=withFace s k) hd run
  rename_i e
  rw [if_neg e]
  split at run
  · rename_i q
    cases run
    rw [if_pos q]
    exact ⟨hd,rfl⟩
  rename_i q
  rw [if_neg q]
  split at run
  · rename_i r
    rw [if_pos r]
    exact refund_interact hd run
  rename_i r
  rw [if_neg r]
  split at run
  · rename_i w
    rw [if_pos w]
    exact refund_interact hd run
  rename_i w
  rw [if_neg w]
  split at run
  · rename_i z
    rw [if_pos z]
    exact refund_interact hd run
  · contradiction

theorem refund_play (hd : d ≤ s.spent) {ks : List Nat} (run : play s ks = some u) :
    d ≤ u.spent ∧ play (refund s d) ks = some (refund u d) := by
  induction ks generalizing s with
  | nil => cases run; exact ⟨hd,rfl⟩
  | cons k ks ih =>
    rw [play,Option.bind_eq_some] at run
    obtain ⟨t,h1,h2⟩ := run
    obtain ⟨dm,hs⟩ := refund_step hd h1
    rw [play,hs]
    exact ih dm h2

#print axioms refund_play

end Keng
