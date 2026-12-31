import Complete
import Prizes
import Middle
import Classification
import Recordings
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Keng

-- Complete is mechanically assembled by build.py. Its theorem must have
-- type Span data 332133 0 332133. Neither a smaller table nor an omitted
-- interval can be substituted for that type.
theorem verifiedEnvelope :
    Envelope (Packed.inPool (Packed.pool Packed.data) 332133) :=
  Packed.all_inputs (by decide) Packed.root Packed.complete

theorem kengta_maximum :
    score routeA = some 13 ∧ score routeB = some 13 ∧
    ∀ ks hp, score ks = some hp → hp ≤ 13 :=
  Packed.kernelRule (n:=332133) (by decide) Packed.root Packed.complete

theorem no_fourteen (ks : List Nat) : score ks ≠ some 14 := by
  intro w
  have h := kengta_maximum.2.2 ks 14 w
  exact (by decide : ¬ (14 ≤ (13 : Nat))) h

theorem maximum_characterization (m : Nat) :
    ((∃ ks, score ks = some m) ∧ (∀ ks hp, score ks = some hp → hp ≤ m)) ↔ m = 13 := by
  constructor
  · rintro ⟨⟨ks,h⟩,u⟩
    exact Nat.le_antisymm (kengta_maximum.2.2 ks m h) (u routeA 13 attainedA)
  · rintro rfl
    exact ⟨⟨routeA,attainedA⟩,kengta_maximum.2.2⟩

-- All optimal runs have the same totals, even if their action order differs.
theorem equality_case {ks : List Nat} {s : Player}
    (run : play initial ks = some s) (win : s.pos = 6) (h : 13 ≤ life s) :
    Optimum s :=
  every_winner verifiedEnvelope run win h

theorem exact_pickups {ks : List Nat} {s : Player}
    (run : play initial ks = some s) (win : s.pos = 6) (h : 13 ≤ life s) :
    ∀ p, p < 169 → valuable (tile p) → (Has s.used p ↔ ¬leftBehind p) :=
  (equality_case run win h).loot

theorem prefix_506 {ks : List Nat} {s : Player}
    (run : play initial ks = some s) (h : Checkpoint.Reached s) :
    506 ≤ s.spent - receipts s :=
  Checkpoint.before verifiedEnvelope run h

-- Conditional proof from the small list of permitted obstacles. It does
-- not use the additional order certificate.
theorem split_cost {ks tail : List Nat} {s u : Player}
    (h : play initial ks = some s) (m : Checkpoint.Mid s)
    (k : play s tail = some u) (win : u.pos=6) (hp : 13 ≤ life u) :
    Checkpoint.ordinary s = 506 ∧ Checkpoint.ordinary u - Checkpoint.ordinary s = 174 ∧
    u.redBill = 0 ∧ u.blackBill = 378 ∧ income u.used = 1071 ∧ life u = 13 :=
  Checkpoint.split_bill verifiedEnvelope middle_chosen h m k win hp

-- The exit condition makes 13 the only possible successful score.
theorem only_score (hp : Nat) : (∃ ks, score ks = some hp) ↔ hp = 13 := by
  constructor
  · rintro ⟨ks,h⟩
    have cap := kengta_maximum.2.2 ks hp h
    change ((play initial ks).bind (fun s =>
      if s.pos = 6 then some (life s) else none)) = some hp at h
    rw [Option.bind_eq_some] at h
    obtain ⟨s,run,fin⟩ := h
    split at fin
    · rename_i e
      cases fin
      exact Nat.le_antisymm cap (exit_threshold run e)
    · contradiction
  · rintro rfl
    exact ⟨routeA,attainedA⟩

-- The additional certificate proves the boundary is compulsory. The
-- statement speaks about a real prefix of the original input list.
theorem mandatory_boundary {ks : List Nat} {u : Player}
    (run : play initial ks = some u) (win : u.pos = 6) : Order.Passes initial ks u :=
  (Order.classify verifiedEnvelope run win).1

theorem forced_split {ks : List Nat} {u : Player}
    (run : play initial ks = some u) (win : u.pos=6) :
    ∃ front tail s, ks = front ++ tail ∧ play initial front = some s ∧
      Order.Boundary s ∧ play s tail = some u ∧
      Checkpoint.ordinary s = 506 ∧ Checkpoint.ordinary u - Checkpoint.ordinary s = 174 ∧
      u.redBill = 0 ∧ u.blackBill = 378 ∧ income u.used = 1071 ∧ life u = 13 := by
  obtain ⟨prefixKs,k,tail,a,b,cut,front,act,_,mid,left⟩ := mandatory_boundary run win
  have eq := equality_case run win (exit_threshold run win)
  have loss : Checkpoint.ordinary b = 506 := mid.2.2.1
  have next : play a [k] = some b := by rw [play,act];rfl
  refine ⟨prefixKs++[k],tail,b,by simp [cut],concat_play front next,mid,left,
    loss,?_,eq.redDamage,eq.blackDamage,eq.total,eq.health⟩
  rw [loss,Checkpoint.ordinary,eq.outside]

-- Exactly 28 journals, with each cell, method and actual damage fixed.
-- The classification forgets walking, turning and collecting items.
theorem exactly_28_orders :
    Order.orders.length = 28 ∧ Order.orders.Nodup ∧
    (Order.orders.all fun w => w.length == 22) = true ∧
    ∀ w, (∃ ks, Order.outcome ks = some (13,w)) ↔ w ∈ Order.orders :=
  ⟨Order.count_orders.1, Order.count_orders.2.1,Order.count_orders.2.2,
    Order.iff_listed verifiedEnvelope⟩

theorem every_clear {ks : List Nat} {u : Player}
    (run : play initial ks = some u) (win : u.pos=6) :
    Optimum u ∧ Order.Passes initial ks u ∧
    ∃ w ∈ Order.orders, Order.outcome ks = some (13,w) :=
  ⟨equality_case run win (exit_threshold run win),Order.classify verifiedEnvelope run win⟩

theorem score_with_shortcuts (hp : Nat) :
    (∃ u, Session initial u ∧ u.pos = 6 ∧ life u = hp) ↔ hp = 13 := by
  rw [← only_score hp]
  constructor
  · rintro ⟨u,playable,win,rfl⟩
    obtain ⟨ks,h⟩ := playable.expand
    exact ⟨ks,by simp [score,h,win]⟩
  · rintro ⟨ks,run⟩
    change ((play initial ks).bind (fun s =>
      if s.pos = 6 then some (life s) else none)) = some hp at run
    rw [Option.bind_eq_some] at run
    obtain ⟨s,h,fin⟩ := run
    split at fin
    · rename_i e
      exact ⟨s,session_iff.mpr ⟨ks,h⟩,e,Option.some.inj fin⟩
    · contradiction

#check kengta_maximum
#print axioms score_with_shortcuts
#check exactly_28_orders
#print axioms Order.examples_at_cut
#print axioms Order.recordings_in_list
#print axioms Order.order_data
#print axioms Order.realized
#print axioms split_cost
#print axioms only_score
#print axioms mandatory_boundary
#print axioms forced_split
#print axioms exactly_28_orders
#print axioms every_clear
#print axioms equality_case
#print axioms exact_pickups
#print axioms prefix_506
#print axioms Packed.complete
#print axioms kengta_maximum
#print axioms no_fourteen
#print axioms maximum_characterization
end Keng
