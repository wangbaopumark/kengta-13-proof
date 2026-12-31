import Boundary
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

-- An annotation is a list of permitted journals for the remaining suffix.
-- An empty list claims no optimal continuation exists from this node.
structure Card where
  x : Node
  suffixes : List Word

def possible (x : Node) (v : Totals) : Prop :=
  Has x.mask 7 ∧ 19 ≤ v.a ∧ 15 ≤ v.d ∧ 3 ≤ v.q ∧ 1071 ≤ v.hp ∧
  x.r.dug = 4 ∧ x.r.usedB = 5 ∧ x.r.cost ≤ 680
instance (x : Node) (v : Totals) : Decidable (possible x v) := by
  unfold possible Has; infer_instance

def Supports (a : Card) (h : Hop) (b : Card) : Prop :=
  b.x = h.dest ∧ ∀ w ∈ b.suffixes, h.act :: w ∈ a.suffixes ∧
    (¬Has a.x.mask 106 → Has b.x.mask 106 →
      h.act = (106,0,0) ∧ boundaryTest b.x = true)

structure Guide (P : Row → Prop) (G : Card → Prop) : Prop where
  close : ∀ a, G a → possible a.x (totals a.x.r.area) →
      a.x.r.cost = 680 ∧ Has a.x.mask 106 ∧ [] ∈ a.suffixes
  next : ∀ a, G a → ∀ h ∈ options a.x,
    Cheaper P h.dest ∨ ∃ b, G b ∧ Supports a h b

variable {s u v : Player} {ks : List Nat} {k : Nat} {x : Node} {a : Card} {w : Word}
         {P : Row → Prop} {G : Card → Prop}

theorem atGoal (t : Tracks u x) (win : u.pos=6) (o : Optimum u) :
    possible x (totals x.r.area) := by
  have f := t.fit
  refine ⟨(t.barriers _ (by decide +kernel)).mpr (f.blackOn (.inr win)),
    Nat.le_trans (Nat.le_of_eq o.attack.symm) (atkMono f.seen),
    Nat.le_trans (Nat.le_of_eq o.defense.symm) (defMono f.seen),
    Nat.le_trans (Nat.le_of_eq o.shield.symm) (gemMono f.seen),
    Nat.le_trans (Nat.le_of_eq o.total.symm) (payMono f.seen),
    t.digs.trans o.tools.1,t.blasts.trans o.tools.2,?_⟩
  have e := o.outside
  have d := f.pay
  omega

theorem follow (env : Envelope P) (g : Guide P G) (ga : G a) (t : Tracks s a.x)
    (run : observe s ks = some (u,w)) (win : u.pos = 6) (o : Optimum u) :
    Paid s a.x ∧ w ∈ a.suffixes ∧ (¬Has a.x.mask 106 → Passes s ks u) := by
  induction ks generalizing s w a with
  | nil =>
    simp only [observe,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨l,m,n⟩ := g.close _ ga (atGoal t win o)
    refine ⟨⟨?_,o.redDamage,fun _ => o.blackDamage⟩,n,fun h => False.elim (h m)⟩
    have bill := o.outside
    have enough := t.fit.pay
    omega
  | cons k ks ih =>
    rw [observe] at run
    cases h : step s k with
    | none => rw [h] at run; contradiction
    | some b =>
      rw [h] at run
      cases suffix : observe b ks with
      | none => simp [suffix] at run
      | some pair =>
        obtain ⟨v,rest⟩ := pair
        simp [suffix] at run
        obtain ⟨rfl,rfl⟩ := run
        rcases t.advance h with quiet|⟨j,mem,action⟩
        · obtain ⟨paid,word,need⟩ := ih ga quiet.track suffix
          obtain ⟨old,en⟩ := quiet.back paid
          rw [en]
          exact ⟨old,word,fun req => (need req).push h⟩
        · rcases g.next _ ga j mem with bad | ⟨c,gc,ce,supp⟩
          · exact False.elim (noSlack env action.track bad (logged suffix) win o)
          have ca : Change s a.x b c.x (some j.act) := ce.symm ▸ action
          obtain ⟨paid,word,need⟩ := ih gc ca.track suffix
          obtain ⟨old,en⟩ := ca.back paid
          obtain ⟨newWord,test⟩ := supp _ word
          rw [en]
          refine ⟨old,newWord,fun req => ?_⟩
          by_cases now : Has c.x.mask 106
          · obtain ⟨act,cut⟩ := test req now
            exact ⟨[],k,ks,s,b,rfl,rfl,h,by rw [en,act],hitBoundary ca.track paid cut,logged suffix⟩
          · exact (need now).push h

#print axioms follow
end Keng.Order
