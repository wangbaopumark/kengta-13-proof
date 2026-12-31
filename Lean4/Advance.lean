import Options
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

def Advance (s : Player) (x : Node) (u : Player) : Prop :=
  Change s x u x none ∨ ∃ h ∈ options x, Change s x u h.dest (some h.act)

variable {s u : Player} {x : Node} {p : Nat}

theorem Tracks.sees (t : Tracks s x) (edge : edgeLaw s.pos p)
    (e : obstacle p) (z : ¬Has s.used p) : existsAt x p = true := by
  have n := mt (t.barriers p e).mp z
  unfold obstacle at e
  have v := t.fit.visible edge (by omega) (by omega) (by omega)
  unfold Has at n v
  simp [existsAt,v,n]

theorem Tracks.battle (t : Tracks s x) (edge : edgeLaw s.pos p) (ph : p < 169)
    (g : 200 ≤ tile p) (z : ¬Has s.used p)
    (ok : canHit (tile p) (atk s.used) (defn s.used) = true)
    (hp : hitLoss s (tile p) < life s) : Advance s x (fight s p) := by
  have f := t.fit
  have vis := t.sees edge (.inr g) z
  right
  by_cases nr : p=20
  · subst p
    have ha : 19 ≤ atk s.used := by
      rw [redTile] at ok
      simp [canHit,mirror,foe] at ok
      omega
    exact ⟨_,redHop vis (Nat.le_trans ha (atkMono f.seen)),t.redStep edge z ok⟩
  by_cases nb : p=7
  · subst p
    have red := (t.barriers 20 (by decide +kernel)).mpr (f.redOn (edge.2.1 rfl))
    have live := mt (t.barriers 7 (.inr g)).mp z
    exact ⟨_,blackHop red live,t.blackStep edge z⟩
  have d0 : 10 ≤ defn s.used := Nat.le_add_right _ _
  have hit' := canTry_of_hit ok (atkMono f.seen) d0
  have l : fee x.r p (gems s.used) ≤ hitLoss s (tile p) :=
    lower_price ok (atkMono f.seen) (defMono f.seen) d0 f.hate
  have al : x.r.cost + fee x.r p (gems s.used) < income x.r.area := by
    have k := f.pay
    have w := payMono f.seen
    unfold life at hp
    omega
  exact ⟨_,fightHop (in_foes ph g nb nr) vis hit' f.green (gemMono f.seen) al,
    t.punch edge g nb nr z l⟩

theorem Tracks.contact (t : Tracks s x) (edge : edgeLaw s.pos p)
    (ph : p < 169) (op : Op) (run : Keng.contact s p op = some u) : Advance s x u := by
  have f := t.fit
  cases op with
  | gentle =>
    simp only [Keng.contact] at run
    split at run
    · rename_i h
      cases run
      have ok := (Bool.and_eq_true _ _ ▸ h).2
      exact .inl (t.itemEvent ok (f.get edge ok) rfl rfl rfl rfl rfl rfl)
    · contradiction
  | pick =>
    simp only [Keng.contact] at run
    split at run
    · rename_i h
      cases run
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,fresh,Bool.not_eq_true'] at h
      have w := h.1.2
      have z : ¬Has s.used p := by simpa [Has] using h.1.1
      have vis := t.sees edge (.inl w) z
      have cap := Nat.lt_of_le_of_lt f.digs (Nat.lt_of_lt_of_le h.2 (axeMono f.seen))
      exact .inr ⟨_,wallHop (in_walls ph w) vis cap,t.digOne (f.wall edge w h.2) w z⟩
    · contradiction
  | bomb =>
    simp only [Keng.contact] at run
    split at run
    · rename_i h
      cases run
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,fresh,Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨cl,w⟩,bn⟩,rn⟩,hb⟩ := h
      have z : ¬Has s.used p := by simpa [Has] using cl
      have nb := mt (gate ph).1.mpr bn
      have nr := mt (gate ph).2.mpr rn
      have vis := t.sees edge (.inr w) z
      have cap := Nat.lt_of_le_of_lt f.bombs (Nat.lt_of_lt_of_le hb (bombMono f.seen))
      exact .inr ⟨_,bombHop (in_foes ph w nb nr) vis cap,t.bombOne (f.explode edge w nr nb hb) w z⟩
    · contradiction
  | walk =>
    simp only [Keng.contact] at run
    split at run
    · rename_i e
      subst p
      split at run
      · cases run
        exact .inl (t.quiet (f.exit edge) (fun _ _ => Iff.rfl) (noEntry rfl) rfl rfl rfl rfl rfl)
      · contradiction
    split at run
    · contradiction
    rename_i ni
    split at run
    · rename_i ok
      cases run
      exact .inl (t.quiet (f.walk ph ni edge ok) (fun _ _ => Iff.rfl) (noEntry rfl) rfl rfl rfl rfl rfl)
    rename_i stop
    split at run
    · rename_i ok
      cases run
      exact .inl (t.itemEvent ok (f.walkItem ph edge ok) rfl rfl rfl rfl rfl rfl)
    split at run
    · rename_i hit
      cases run
      exact t.battle edge ph hit.1 (fun h => stop (.inr h)) hit.2.1 hit.2.2
    · contradiction

theorem Tracks.interaction (t : Tracks s x) (e : s.pos ≠ 6)
    {d : Nat} {op : Op} (run : interact s d op = some u) : Advance s x u := by
  simp only [interact] at run
  split at run
  · rename_i h
    exact t.contact (edge_ok t.fit.pos e t.fit.iron h.1 h.2) h.2 op run
  · contradiction

theorem Change.removeFace {d : Nat} {y : Node} {e : Option Act}
    (c : Change (withFace s d) x u y e) : Change s x u y e := by
  refine ⟨c.track,fun h => ?_⟩
  obtain ⟨a,b⟩ := c.back h
  exact ⟨⟨a.eq,a.red,a.black⟩,b⟩

theorem Tracks.advance (t : Tracks s x) {k : Nat} (h : step s k = some u) : Advance s x u := by
  unfold step at h
  split at h
  · contradiction
  rename_i e
  split at h
  · have face : Tracks (withFace s k) x := ⟨t.fit.look _,t.barriers,t.digs,t.blasts,t.blank⟩
    rcases face.interaction e h with a|⟨l,m,c⟩
    · exact .inl a.removeFace
    · exact .inr ⟨l,m,c.removeFace⟩
  split at h
  · cases h
    exact .inl (t.quiet (t.fit.look _) (fun _ _ => Iff.rfl) (noEntry rfl) rfl rfl rfl rfl rfl)
  split at h
  · exact t.interaction e h
  split at h
  · exact t.interaction e h
  split at h
  · exact t.interaction e h
  · contradiction

#print axioms Tracks.advance
end Keng.Order
