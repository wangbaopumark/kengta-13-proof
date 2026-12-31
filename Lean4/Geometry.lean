import Terrain
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

-- A second use of the local geometry, independent of any candidate prices.
def Restricted (m : Nat) (s : Player) : Prop :=
  ∀ p, Has s.used p → (tile p = 1 ∨ 200 ≤ tile p) → sight p ⊑ m

structure Area (m : Nat) (s : Player) : Prop where
  pos : s.pos < 169
  iron : tile s.pos ≠ 86
  seen : s.used ⊑ m
  trail : ∀ i, Has s.used i → sight i ⊑ m
  spot : sight s.pos ⊑ m

structure Link (m : Nat) (s u : Player) : Prop where
  growth : s.used ⊑ u.used
  inside : Restricted m u → Area m s → Area m u

variable {m p : Nat} {s u : Player}

theorem Link.simple (m : Nat) (s u : Player) (a : s.pos = u.pos) (b : s.used = u.used) :
    Link m s u := by
  constructor
  · rw [b]; exact subSelf _
  · intro _ old
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [←a];exact old.pos
    · rw [←a];exact old.iron
    · rw [←b];exact old.seen
    · rw [←b];exact old.trail
    · rw [←a];exact old.spot

theorem Link.thenLink {v : Player} (a : Link m s u) (b : Link m u v) : Link m s v :=
  ⟨via a.growth b.growth, fun e f =>
    b.inside e (a.inside (fun p h => e p (b.growth p h)) f)⟩

theorem areaMark (a : u.used = mark s.used p) (pos : u.pos = s.pos ∨ u.pos = p)
    (ph : p < 169) (e : edgeLaw s.pos p)
    (kind : tile p = 1 ∨ 200 ≤ tile p ∨ item p = true) : Link m s u := by
  have q := kind
  simp only [item,Bool.and_eq_true,decide_eq_true_eq] at q
  constructor
  · rw [a];exact markSub _ _
  intro gate old
  have tag := old.spot p (e.2.2.1 (by omega) (by omega) (by
    intro z
    have v : tile p=90 := z ▸ endTile
    omega))
  have now : sight p ⊑ m := by
    rcases kind with wall|mob|it
    · exact gate p (a.symm ▸ (marked.mpr (.inr rfl))) (.inl wall)
    · exact gate p (a.symm ▸ (marked.mpr (.inr rfl))) (.inr mob)
    · exact via (inside_ok.mp (e.2.2.2 (.inr (.inl it)))) old.spot
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact pos.elim (fun z => z ▸ old.pos) (fun z => z ▸ ph)
  · rcases pos with h|h
    · rw [h];exact old.iron
    · rw [h];omega
  · rw [a]; exact markBound old.seen tag
  · rw [a];intro i hi
    rcases marked.mp hi with v|v
    · exact old.trail i v
    · rw [←v];exact now
  · rcases pos with h|h
    · rw [h];exact old.spot
    · rw [h];exact now

theorem link_contact {op : Op} (ph : p < 169) (edge : edgeLaw s.pos p)
    (h : contact s p op = some u) : Link m s u := by
  cases op with
  | gentle | pick | bomb =>
    simp only [contact] at h
    split at h
    · rename_i ok
      cases h
      simp only [canTake,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      first
      | exact areaMark rfl (.inl rfl) ph edge (.inr (.inr ok.2))
      | exact areaMark rfl (.inl rfl) ph edge (.inl ok.1.2)
      | exact areaMark rfl (.inl rfl) ph edge (.inr (.inl ok.1.1.1.2))
    · contradiction
  | walk =>
    simp only [contact] at h
    split at h
    · rename_i ex
      split at h
      · cases h;subst p
        exact ⟨subSelf _,fun _ g =>
          ⟨ph,by change tile 6 ≠ 86; rw [endTile];decide,g.seen,g.trail,
            via (inside_ok.mp (edge.2.2.2 (.inr (.inr (.inr rfl))))) g.spot⟩⟩
      · contradiction
    split at h
    · contradiction
    rename_i notIron
    split at h
    · rename_i ok
      cases h
      refine ⟨subSelf _,fun _ g => ⟨ph,notIron,g.seen,g.trail,?_⟩⟩
      exact ok.elim (fun q => via (inside_ok.mp (edge.2.2.2 (.inl q))) g.spot) (g.trail _)
    split at h
    · rename_i ok
      cases h
      exact areaMark rfl (.inr rfl) ph edge (.inr (.inr ok))
    split at h
    · rename_i ok
      cases h
      have he : (fight s p).used = mark s.used p := by
        unfold fight; dsimp only; split; rfl; split <;> rfl
      have hg : (fight s p).pos = s.pos := by
        unfold fight; dsimp only; split; rfl; split <;> rfl
      exact areaMark he (.inl hg) ph edge (.inr (.inl ok.1))
    · contradiction

theorem link_interact {d : Nat} {op : Op} (e : s.pos ≠ 6)
    (run : interact s d op = some u) : Link m s u := by
  simp only [interact] at run
  split at run
  · rename_i h
    have w (old : Area m s) := link_contact (m:=m) h.2 (edge_ok old.pos e old.iron h.1 h.2) run
    have sub : s.used ⊑ u.used := by
      cases op <;> simp only [contact] at run <;> repeat' first | split at run | contradiction
      all_goals cases run
      all_goals try first | exact subSelf _ | exact markSub _ _
      unfold fight; dsimp only;split; exact markSub _ _;split <;> exact markSub _ _
    exact ⟨sub,fun g old => (w old).inside g old⟩
  · contradiction


theorem link_step {k : Nat} (h : step s k = some u) : Link m s u := by
  unfold step at h
  split at h
  · contradiction
  rename_i e
  split at h
  · exact (Link.simple m s (withFace s k) rfl rfl).thenLink (link_interact e h)
  split at h
  · cases h; exact Link.simple _ _ _ rfl rfl
  split at h
  · exact link_interact e h
  split at h
  · exact link_interact e h
  split at h
  · exact link_interact e h
  · contradiction

theorem link_play {ks : List Nat} (h : play s ks = some u) : Link m s u := by
  induction ks generalizing s with
  | nil => cases h; exact Link.simple _ _ _ rfl rfl
  | cons k ks ih =>
    rw [play,Option.bind_eq_some] at h
    obtain ⟨v,a,b⟩ := h
    exact (link_step a).thenLink (ih b)

theorem restricted_area {ks : List Nat} (h : play initial ks = some u)
    (start : sight 162 ⊑ m) (e : Restricted m u) : Area m u := by
  apply (link_play h).inside e
  exact ⟨by decide,by change tile 162 ≠ 86; rw [startTile]; decide,zeroSub _,
    by intro i h; simp [initial,Has] at h, start⟩
#print axioms restricted_area

end Keng
