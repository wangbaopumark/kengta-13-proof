import Game
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- Instant movement across cleared terrain. The game checks reachability
-- along neighbours without a trigger. We allow any final facing.
-- No length bound or specific pathfinding algorithm is assumed.
def OpenCell (mask p : Nat) : Prop :=
  p < 169 ∧ p ≠ 6 ∧ tile p ≠ 86 ∧ (tile p = 0 ∨ Has mask p)

inductive Connected (mask : Nat) (src : Nat) : Nat → Prop
  | here (e : src ≠ 6) : Connected mask src src
  | extend {p d : Nat} (old : Connected mask src p)
      (dir : d < 4) (free : OpenCell mask (nextCell p d)) :
      Connected mask src (nextCell p d)

-- A failed click/menu action may leave the state unchanged or only
-- turn the hero. The latter is also an ordinary key.
inductive Command : Player → Player → Prop
  | key {s u k} (ok : step s k = some u) : Command s u
  | idle (s) : Command s s
  | direct {s p d} (path : Connected s.used s.pos p) (face : d < 4) :
      Command s (withFace (moveTo s p) d)

inductive Session : Player → Player → Prop
  | nil (s) : Session s s
  | cons {s v u} (first : Command s v) (next : Session v u) : Session s u

variable {s u v : Player} {ks tail : List Nat} {p d : Nat}

theorem concat_play (h : play s ks = some u) (k : play u tail = some v) :
    play s (ks ++ tail) = some v := by
  induction ks generalizing s with
  | nil => cases h;exact k
  | cons x xs ih =>
    rw [play,Option.bind_eq_some] at h
    obtain ⟨w,a,b⟩ := h
    rw [List.cons_append,play,a]
    exact ih b

theorem free_step (ne : s.pos ≠ 6) (dir : d < 4)
    (free : OpenCell s.used (nextCell s.pos d)) :
    step s d = some (moveTo (withFace s d) (nextCell s.pos d)) := by
  obtain ⟨bound,e,w,empty⟩ := free
  simp only [step,if_neg ne,if_pos dir,interact,withFace,if_pos (And.intro dir bound),
    contact,if_neg e,if_neg w,if_pos empty]

theorem expand_walk (path : Connected s.used s.pos p) :
    ∃ ks u, play s ks = some u ∧ u.pos = p ∧ u.pos ≠ 6 ∧
        u = withFace (moveTo s p) u.face := by
  induction path with
  | here e => exact ⟨[],s,rfl,rfl,e,rfl⟩
  | @extend p d old dir free ih =>
    obtain ⟨ks,u,a,b,e,eq⟩ := ih
    have mask : u.used = s.used := by rw [eq];rfl
    have room : OpenCell u.used (nextCell u.pos d) := by rw [mask,b];exact free
    have step1 := free_step e dir room
    refine ⟨ks++[d],moveTo (withFace u d) (nextCell u.pos d),concat_play a ?_,?_,room.2.1,?_⟩
    · rw [play,step1];rfl
    · exact congrArg (fun i => nextCell i d) b
    · rw [b,eq]
      rfl

theorem Command.expand (c : Command s u) : ∃ ks, play s ks = some u := by
  cases c with
  | key ok => exact ⟨[_],by rw [play,ok];rfl⟩
  | idle => exact ⟨[],rfl⟩
  | @direct p d path face =>
    obtain ⟨ks,w,run,_,ne,eq⟩ := expand_walk path
    have turn : step w (d+4) = some (withFace w d) := by
      simp only [step,if_neg ne,if_neg (show ¬ d+4 < 4 by omega),if_pos (show d+4 < 8 by omega),
        Nat.add_sub_cancel]
    refine ⟨ks++[d+4],concat_play run ?_⟩
    rw [play,turn,eq]
    rfl

theorem Session.expand (r : Session s u) : ∃ ks, play s ks = some u := by
  induction r with
  | nil => exact ⟨[],rfl⟩
  | cons first _ ih =>
    obtain ⟨a,h⟩ := first.expand
    obtain ⟨b,k⟩ := ih
    exact ⟨a++b,concat_play h k⟩

theorem session_iff : Session s u ↔ ∃ ks, play s ks = some u := by
  refine ⟨Session.expand,?_⟩
  rintro ⟨keys,h⟩
  induction keys generalizing s with
  | nil => cases h;exact .nil _
  | cons k tail ih =>
    rw [play,Option.bind_eq_some] at h
    obtain ⟨w,a,b⟩ := h
    exact .cons (.key a) (ih b)

#print axioms session_iff
end Keng
