import Game
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

variable {s u : Player} {d p k : Nat} {op : Op} {ks : List Nat}

-- The exit temporarily deducts 12 HP before restoring it.
theorem exit_contact (ne : s.pos ≠ 6) (h : contact s p op = some u) :
    u.pos = 6 → 13 ≤ life u := by
  cases op with
  | gentle | pick | bomb =>
    simp only [contact] at h
    split at h
    · cases h; exact fun z => False.elim (ne z)
    · contradiction
  | walk =>
    simp only [contact] at h
    split at h
    · split at h
      · rename_i hp
        cases h;exact fun _ => hp
      · contradiction
    rename_i notGoal
    split at h
    · contradiction
    split at h
    · cases h;exact fun z => False.elim (notGoal z)
    split at h
    · cases h;exact fun z => False.elim (notGoal z)
    split at h
    · cases h
      have same : (fight s p).pos = s.pos := by
        unfold fight; dsimp only;split;rfl;split <;> rfl
      exact fun z => False.elim (ne (same.symm.trans z))
    · contradiction

theorem exit_interact (ne : s.pos ≠ 6) (h : interact s d op = some u) :
    u.pos = 6 → 13 ≤ life u := by
  simp only [interact] at h
  split at h
  · exact exit_contact ne h
  · contradiction

theorem exit_step (h : step s k = some u) :
    u.pos = 6 → 13 ≤ life u := by
  unfold step at h
  split at h
  · contradiction
  rename_i ne
  split at h
  · exact exit_interact (s:=withFace s k) ne h
  split at h
  · cases h;exact fun z => False.elim (ne z)
  split at h
  · exact exit_interact ne h
  split at h
  · exact exit_interact ne h
  split at h
  · exact exit_interact ne h
  · contradiction

theorem exit_threshold (h : play initial ks = some u) (win : u.pos=6) : 13 ≤ life u := by
  have stepwise {s : Player} (e : s.pos=6 → 13 ≤ life s) (q : play s ks = some u) : 13 ≤ life u := by
    clear h
    induction ks generalizing s with
    | nil => cases q; exact e win
    | cons k ks ih =>
      rw [play,Option.bind_eq_some] at q
      obtain ⟨v,a,b⟩ := q
      exact ih (exit_step a) b
  exact stepwise (fun z => False.elim ((by decide : initial.pos≠6) z)) h

#print axioms exit_threshold
end Keng
